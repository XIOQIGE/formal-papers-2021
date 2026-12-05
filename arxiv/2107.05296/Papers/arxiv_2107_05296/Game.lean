module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar, Felipe Ferreira Santos,
   "Separating LREC from LFP", arXiv:2107.05296, https://arxiv.org/abs/2107.05296. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05296.Lrec
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The `LREC_=` Ehrenfeucht–Fraïssé Game and Adequacy Theorem

This module formalizes Section 3.1 (`game.tex`, `arXiv:2107.05296`)
of Dawar and Ferreira Santos, *Separating LREC from LFP*: partial injections and partial
isomorphisms, the weighted quotient double-counting lemma for finite semi-graphs, the `LREC_=`
game (`def:game`), and the game adequacy theorem (`game-thm`).

## Main definitions

* `Papers.arxiv_2107_05296.PartialInj`: finite-domain partial injections on a universe `U`.
* `Papers.arxiv_2107_05296.PartialInj.IsPartialIso`: partial isomorphisms preserving constants
  and relations between two `L`-structures on the same universe.
* `Papers.arxiv_2107_05296.GraphMoveWins`: Duplicator winning condition inside a graph move.
* `Papers.arxiv_2107_05296.LrecGameWins`: Duplicator winning condition in the `(q, r)`-budget
  `LREC_=` game (Definition `def:game`).

## Main results

* `Papers.arxiv_2107_05296.ncard_quot_eq_of_equiv_classCard`: weighted double-counting theorem
  for quotient cardinalities of finite semi-graphs.
* `Papers.arxiv_2107_05296.lrec_realize_iff_of_gameWins`: Theorem `game-thm` (`game.tex:131-134`).
* `Papers.arxiv_2107_05296.lrec_sentenceRealize_iff_of_gameWins`: sentence adequacy corollary.
-/

public section

namespace Papers.arxiv_2107_05296

universe u v

open FirstOrder Language Structure

/-! ### Partial injections and partial isomorphisms (`game.tex:49-62`) -/

/-- A finite-domain partial injection on a universe `U`. -/
@[ext]
structure PartialInj (U : Type*) where
  /-- The finite domain of the partial map. -/
  dom : Finset U
  /-- Underlying function (meaningful on `dom`). -/
  toFun : U → U
  /-- Injectivity on `dom`. -/
  injOn : Set.InjOn toFun dom

namespace PartialInj

/-- `g` extends `f` if `f.dom ⊆ g.dom` and `g.toFun` agrees with `f.toFun` on `f.dom`. -/
@[expose] def Extends {U : Type*} (f g : PartialInj U) : Prop :=
  f.dom ⊆ g.dom ∧ Set.EqOn g.toFun f.toFun f.dom

theorem extends_refl {U : Type*} (f : PartialInj U) : f.Extends f :=
  ⟨Finset.Subset.rfl, Set.eqOn_refl _ _⟩

theorem extends_trans {U : Type*} {f g h : PartialInj U}
    (hfg : f.Extends g) (hgh : g.Extends h) : f.Extends h :=
  ⟨hfg.1.trans hgh.1, (hgh.2.mono hfg.1).trans hfg.2⟩

/-- Extend a partial injection `f` to `insert a f.dom` using a global bijection `g : U ≃ U`
that agrees with `f` on `f.dom`. -/
@[expose] noncomputable def extendWith {U : Type*} (f : PartialInj U) (g : U ≃ U)
    (a : U) : PartialInj U := by
  classical
  exact {
    dom := insert a f.dom
    toFun := g
    injOn := g.injective.injOn
  }

theorem extendWith_dom {U : Type*} (f : PartialInj U) (g : U ≃ U) (a : U) :
    (f.extendWith g a).dom = by classical exact insert a f.dom := rfl

theorem extendWith_toFun {U : Type*} (f : PartialInj U) (g : U ≃ U) (a : U) :
    (f.extendWith g a).toFun = g := rfl

theorem extends_extendWith {U : Type*} (f : PartialInj U) (g : U ≃ U)
    (hg : Set.EqOn g f.toFun f.dom) (a : U) : f.Extends (f.extendWith g a) := by
  classical
  exact ⟨Finset.subset_insert a f.dom, hg⟩

/-- Apply a partial injection `f` to the element coordinates of a mixed semi-graph tuple. -/
@[expose] def applyTuple {U : Type*} {ce cn N : ℕ} (f : PartialInj U)
    (u : (Fin ce → U) × (Fin cn → Fin (N + 1))) :
    (Fin ce → U) × (Fin cn → Fin (N + 1)) :=
  (f.toFun ∘ u.1, u.2)

/-- The finite set of universe elements appearing in a mixed semi-graph tuple. -/
noncomputable def tupleSet {U : Type*} {ce cn N : ℕ}
    (u : (Fin ce → U) × (Fin cn → Fin (N + 1))) : Finset U := by
  classical
  exact Finset.univ.image u.1

theorem mem_tupleSet {U : Type*} {ce cn N : ℕ}
    (u : (Fin ce → U) × (Fin cn → Fin (N + 1))) (i : Fin ce) :
    u.1 i ∈ tupleSet u := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem mem_tupleSet_iff {U : Type*} {ce cn N : ℕ}
    (u : (Fin ce → U) × (Fin cn → Fin (N + 1))) (x : U) :
    x ∈ tupleSet u ↔ ∃ i : Fin ce, u.1 i = x := by
  classical
  simp [tupleSet]

theorem card_tupleSet_le {U : Type*} {ce cn N : ℕ}
    (u : (Fin ce → U) × (Fin cn → Fin (N + 1))) :
    (tupleSet u).card ≤ ce := by
  classical
  calc (tupleSet u).card ≤ (Finset.univ : Finset (Fin ce)).card := Finset.card_image_le
    _ = ce := by simp

/-- `f` is a partial isomorphism between two `L`-structures `sA` and `sB` on `U` if it maps
every constant of `L` from `sA` to `sB` (with all `sA`-constants in `f.dom`) and preserves all
relations of `L` on `f.dom`. -/
@[expose] def IsPartialIso {L : Language.{u, v}} {U : Type*}
    (sA sB : L.Structure U) (f : PartialInj U) : Prop :=
  (∀ c : L.Constants,
    @funMap L U sA 0 c Fin.elim0 ∈ f.dom ∧
    f.toFun (@funMap L U sA 0 c Fin.elim0) = @funMap L U sB 0 c Fin.elim0) ∧
  ∀ {a : ℕ} (R : L.Relations a) (xs : Fin a → U),
    (∀ i, xs i ∈ f.dom) →
    (@RelMap L U sA a R xs ↔ @RelMap L U sB a R (f.toFun ∘ xs))

theorem eval_mem_dom {L : Language.{u, v}} {U : Type*} {sA sB : L.Structure U}
    {f : PartialInj U} (hf : f.IsPartialIso sA sB) {e : ℕ} {α : Fin e → U}
    (hα : ∀ i, α i ∈ f.dom) (t : ElemTerm L e) :
    @ElemTerm.eval L e U sA α t ∈ f.dom := by
  cases t with
  | var i => exact hα i
  | const c => exact (hf.1 c).1

theorem eval_map {L : Language.{u, v}} {U : Type*} {sA sB : L.Structure U}
    {f : PartialInj U} (hf : f.IsPartialIso sA sB) {e : ℕ} {α : Fin e → U}
    (t : ElemTerm L e) :
    f.toFun (@ElemTerm.eval L e U sA α t) = @ElemTerm.eval L e U sB (f.toFun ∘ α) t := by
  cases t with
  | var i => rfl
  | const c => exact (hf.1 c).2

end PartialInj

/-! ### Weighted double-counting on finite semi-graphs -/

/-- Weighted double-counting formula for the cardinality of a `≅`-invariant subset of the quotient
of a finite semi-graph. -/
private theorem ncard_quot_eq_sum_inv_classCard {V : Type*} [Fintype V] (G : SemiGraph V)
    (P : V → Prop) (hP : ∀ u v, G.equivRel u v → (P u ↔ P v)) :
    (Set.ncard {c : G.Quot | Quotient.lift P (fun _ _ h => propext (hP _ _ h)) c} : ℚ) =
      ∑ v : V, by classical exact if P v then (G.classCard v : ℚ)⁻¹ else 0 := by
  classical
  let Q : G.Quot → Prop := Quotient.lift P (fun _ _ h => propext (hP _ _ h))
  have : Fintype G.Quot := Fintype.ofFinite G.Quot
  have hfib : (∑ v : V, if P v then (G.classCard v : ℚ)⁻¹ else 0) =
      ∑ c : G.Quot, ∑ v ∈ Finset.univ.filter (fun v => Quotient.mk G.setoid v = c),
        if P v then (G.classCard v : ℚ)⁻¹ else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk G.setoid)
      (fun _ _ => Finset.mem_univ _)]
  rw [hfib]
  have hterm : ∀ c : G.Quot,
      (∑ v ∈ Finset.univ.filter (fun v => Quotient.mk G.setoid v = c),
        if P v then (G.classCard v : ℚ)⁻¹ else 0) = if Q c then (1 : ℚ) else 0 := by
    intro c
    induction c using Quotient.inductionOn with
    | h u =>
      have hcard_eq : (Finset.univ.filter (fun v => Quotient.mk G.setoid v =
          Quotient.mk G.setoid u)).card = G.classCard u := by
        rw [SemiGraph.classCard_eq_ncard, ← Set.ncard_coe_finset]
        congr 1
        ext v
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact Quotient.eq (r := G.setoid)
      have hpos : (G.classCard u : ℚ) ≠ 0 := by
        exact_mod_cast (G.classCard_pos u).ne'
      have hcongr : ∀ v ∈ Finset.univ.filter (fun v => Quotient.mk G.setoid v =
          Quotient.mk G.setoid u),
          (if P v then (G.classCard v : ℚ)⁻¹ else 0) =
            if P u then (G.classCard u : ℚ)⁻¹ else 0 := by
        intro v hv
        have heqv : G.equivRel v u :=
          (Quotient.eq (r := G.setoid)).mp (Finset.mem_filter.mp hv).2
        rw [G.classCard_congr heqv]
        by_cases hPu : P u
        · simp [hPu, (hP v u heqv).mpr hPu]
        · simp [hPu, mt (hP v u heqv).mp hPu]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_eq, nsmul_eq_mul]
      change (G.classCard u : ℚ) * (if P u then (G.classCard u : ℚ)⁻¹ else 0) =
        if P u then 1 else 0
      by_cases hPu : P u
      · simp [hPu, mul_inv_cancel₀ hpos]
      · simp [hPu]
  rw [Finset.sum_congr rfl fun c _ => hterm c]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext c
  simp [Q]

/-- If a bijection `Φ : V ≃ V` matches `≅`-invariant predicates `P₁, P₂` and preserves equivalence
class sizes on finite semi-graphs `G₁, G₂`, then the quotient sets `{[v] | P₁ v}` and
`{[w] | P₂ w}` have the same cardinality. -/
theorem ncard_quot_eq_of_equiv_classCard {V : Type*} [Finite V]
    (G₁ G₂ : SemiGraph V) (P₁ P₂ : V → Prop)
    (hP₁ : ∀ u v, G₁.equivRel u v → (P₁ u ↔ P₁ v))
    (hP₂ : ∀ u v, G₂.equivRel u v → (P₂ u ↔ P₂ v))
    (Φ : V ≃ V)
    (hmatch : ∀ v, P₁ v ↔ P₂ (Φ v))
    (hcard : ∀ v, G₂.classCard (Φ v) = G₁.classCard v) :
    Set.ncard {c : G₁.Quot | Quotient.lift P₁ (fun _ _ h => propext (hP₁ _ _ h)) c} =
      Set.ncard {c : G₂.Quot | Quotient.lift P₂ (fun _ _ h => propext (hP₂ _ _ h)) c} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  apply Nat.cast_injective (R := ℚ)
  rw [ncard_quot_eq_sum_inv_classCard G₁ P₁ hP₁, ncard_quot_eq_sum_inv_classCard G₂ P₂ hP₂]
  conv_rhs => rw [← Equiv.sum_comp Φ]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hcard v]
  by_cases hv : P₁ v
  · simp [hv, (hmatch v).mp hv]
  · simp [hv, mt (hmatch v).mpr hv]

/-! ### The `LREC_=` game (`def:game`, `game.tex:54-127`) -/

/-- Duplicator winning condition for a graph-move subgame on semi-graphs `G_A, G_B` over
`(Fin ce → U) × (Fin cn → Fin (Nat.card U + 1))`, parameterized by the base partial map `f`,
the exit winning predicate `NextWin`, the counter `ℓ`, the current tuple `a`, and the current
partial map `h`. -/
def GraphMoveWins {U : Type*} [Finite U] {ce cn : ℕ}
    (G_A G_B : SemiGraph ((Fin ce → U) × (Fin cn → Fin (Nat.card U + 1))))
    (f : PartialInj U) (NextWin : PartialInj U → Prop) :
    ℕ → (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1)) → PartialInj U → Prop
  | 0, a, h =>
      ∃ k : Finset U → PartialInj U,
        let Φ : (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1)) →
            (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1)) :=
          fun v => (k (PartialInj.tupleSet v)).applyTuple v
        (∀ Y : Finset U, Y.card ≤ ce → f.Extends (k Y) ∧ Y ⊆ (k Y).dom) ∧
        Function.Bijective Φ ∧
        (∀ u, G_B.equivRel (Φ u) (h.applyTuple a) ↔ G_A.equivRel u a) ∧
        (∀ u, G_A.equivRel u a → NextWin (k (PartialInj.tupleSet u)))
  | ℓ + 1, a, h =>
      ∃ k : Finset U → PartialInj U,
        let Φ : (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1)) →
            (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1)) :=
          fun v => (k (PartialInj.tupleSet v)).applyTuple v
        (∀ Y : Finset U, Y.card ≤ ce → f.Extends (k Y) ∧ Y ⊆ (k Y).dom) ∧
        Function.Bijective Φ ∧
        (∀ u, G_B.equivRel (Φ u) (h.applyTuple a) ↔ G_A.equivRel u a) ∧
        (∀ u, G_A.equivRel u a → NextWin (k (PartialInj.tupleSet u))) ∧
        (∀ v, G_B.quotEdge (h.applyTuple a) (Φ v) ↔ G_A.quotEdge a v) ∧
        (∀ v, G_B.quotInDegree (Φ v) = G_A.quotInDegree v) ∧
        (∀ v, G_B.classCard (Φ v) = G_A.classCard v) ∧
        (∀ a', G_A.quotEdge a a' →
          GraphMoveWins G_A G_B f NextWin (ℓ / G_A.quotInDegree a') a'
            (k (PartialInj.tupleSet a')))
termination_by ℓ _ _ => ℓ
decreasing_by
  exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

theorem graphMoveWins_zero {U : Type*} [Finite U] {ce cn : ℕ}
    (G_A G_B : SemiGraph ((Fin ce → U) × (Fin cn → Fin (Nat.card U + 1))))
    (f : PartialInj U) (NextWin : PartialInj U → Prop)
    (a : (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1))) (h : PartialInj U) :
    GraphMoveWins G_A G_B f NextWin 0 a h ↔
      ∃ k : Finset U → PartialInj U,
        let Φ := fun v => (k (PartialInj.tupleSet v)).applyTuple v
        (∀ Y : Finset U, Y.card ≤ ce → f.Extends (k Y) ∧ Y ⊆ (k Y).dom) ∧
        Function.Bijective Φ ∧
        (∀ u, G_B.equivRel (Φ u) (h.applyTuple a) ↔ G_A.equivRel u a) ∧
        (∀ u, G_A.equivRel u a → NextWin (k (PartialInj.tupleSet u))) := by
  rw [GraphMoveWins]

theorem graphMoveWins_succ {U : Type*} [Finite U] {ce cn : ℕ}
    (G_A G_B : SemiGraph ((Fin ce → U) × (Fin cn → Fin (Nat.card U + 1))))
    (f : PartialInj U) (NextWin : PartialInj U → Prop) (ℓ : ℕ)
    (a : (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1))) (h : PartialInj U) :
    GraphMoveWins G_A G_B f NextWin (ℓ + 1) a h ↔
      ∃ k : Finset U → PartialInj U,
        let Φ := fun v => (k (PartialInj.tupleSet v)).applyTuple v
        (∀ Y : Finset U, Y.card ≤ ce → f.Extends (k Y) ∧ Y ⊆ (k Y).dom) ∧
        Function.Bijective Φ ∧
        (∀ u, G_B.equivRel (Φ u) (h.applyTuple a) ↔ G_A.equivRel u a) ∧
        (∀ u, G_A.equivRel u a → NextWin (k (PartialInj.tupleSet u))) ∧
        (∀ v, G_B.quotEdge (h.applyTuple a) (Φ v) ↔ G_A.quotEdge a v) ∧
        (∀ v, G_B.quotInDegree (Φ v) = G_A.quotInDegree v) ∧
        (∀ v, G_B.classCard (Φ v) = G_A.classCard v) ∧
        (∀ a', G_A.quotEdge a a' →
          GraphMoveWins G_A G_B f NextWin (ℓ / G_A.quotInDegree a') a'
            (k (PartialInj.tupleSet a'))) := by
  rw [GraphMoveWins]

/-- **Definition `def:game`** (`game.tex:54-127`): Duplicator has a winning strategy in the
`q`-degree `LREC_=` game with remaining rank budget `r` on structures `(U, sA)` and `(U, sB)`
from position `f : PartialInj U`. -/
def LrecGameWins {L : Language.{u, v}} {U : Type*} [Finite U]
    (sA sB : L.Structure U) (q : ℕ) (r : ℕ) (f : PartialInj U) : Prop :=
  f.IsPartialIso sA sB ∧
  (1 ≤ r →
    ∃ g : U ≃ U, Set.EqOn g f.toFun f.dom ∧
      ∀ a : U, LrecGameWins sA sB q (r - 1) (f.extendWith g a)) ∧
  (∀ (ce cn : ℕ) (_hc : 0 < ce + cn) (_h2c : 2 * (ce + cn) ≤ r)
    (e m : ℕ) (α : Fin e → U) (_hα : ∀ i, α i ∈ f.dom)
    (β : Fin m → Fin (Nat.card U + 1))
    (φE φSim : LrecFormula L (e + ce + ce) (m + cn + cn))
    (_hE_rank : φE.rank ≤ r - 2 * (ce + cn))
    (_hSim_rank : φSim.rank ≤ r - 2 * (ce + cn))
    (_hE_deg : φE.iterDeg ≤ q)
    (_hSim_deg : φSim.iterDeg ≤ q)
    (a₀ : (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1)))
    (_ha₀ : ∀ i, a₀.1 i ∈ f.dom)
    (ℓ₀ : ℕ) (_hℓ₀ : ℓ₀ < (Nat.card U + 1) ^ q),
    GraphMoveWins
      (@LrecFormula.inducedSemiGraph L U sA e m ce cn φE φSim α β)
      (@LrecFormula.inducedSemiGraph L U sB e m ce cn φE φSim (f.toFun ∘ α) β)
      f
      (LrecGameWins sA sB q (r - (ce + cn)))
      ℓ₀ a₀ f)
termination_by r
decreasing_by
  · omega
  · omega

/-- Unfolding characterization of `LrecGameWins`. -/
theorem lrecGameWins_iff {L : Language.{u, v}} {U : Type*} [Finite U]
    (sA sB : L.Structure U) (q r : ℕ) (f : PartialInj U) :
    LrecGameWins sA sB q r f ↔
      f.IsPartialIso sA sB ∧
      (1 ≤ r →
        ∃ g : U ≃ U, Set.EqOn g f.toFun f.dom ∧
          ∀ a : U, LrecGameWins sA sB q (r - 1) (f.extendWith g a)) ∧
      (∀ (ce cn : ℕ) (_hc : 0 < ce + cn) (_h2c : 2 * (ce + cn) ≤ r)
        (e m : ℕ) (α : Fin e → U) (_hα : ∀ i, α i ∈ f.dom)
        (β : Fin m → Fin (Nat.card U + 1))
        (φE φSim : LrecFormula L (e + ce + ce) (m + cn + cn))
        (_hE_rank : φE.rank ≤ r - 2 * (ce + cn))
        (_hSim_rank : φSim.rank ≤ r - 2 * (ce + cn))
        (_hE_deg : φE.iterDeg ≤ q)
        (_hSim_deg : φSim.iterDeg ≤ q)
        (a₀ : (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1)))
        (_ha₀ : ∀ i, a₀.1 i ∈ f.dom)
        (ℓ₀ : ℕ) (_hℓ₀ : ℓ₀ < (Nat.card U + 1) ^ q),
        GraphMoveWins
          (@LrecFormula.inducedSemiGraph L U sA e m ce cn φE φSim α β)
          (@LrecFormula.inducedSemiGraph L U sB e m ce cn φE φSim (f.toFun ∘ α) β)
          f
          (LrecGameWins sA sB q (r - (ce + cn)))
          ℓ₀ a₀ f) := by
  conv_lhs => rw [LrecGameWins]

/-- The `k`-step `q`-degree `LREC_=` game from `f` (`def:game`, `game.tex:54-62`). -/
@[expose] def LrecGame {L : Language.{u, v}} {U : Type*} [Finite U]
    (sA sB : L.Structure U) (k q : ℕ) (f : PartialInj U) : Prop :=
  f.dom.card ≤ k ∧ LrecGameWins sA sB q (k - f.dom.card) f

/-! ### Game adequacy theorem (`game-thm`, `game.tex:131-198`) -/

private theorem chiHat_iff_of_graphMoveWins {U : Type*} [Finite U] {ce cn : ℕ}
    (G_A G_B : SemiGraph ((Fin ce → U) × (Fin cn → Fin (Nat.card U + 1))))
    (C_A C_B : ((Fin ce → U) × (Fin cn → Fin (Nat.card U + 1))) → Set ℕ)
    (f : PartialInj U) (NextWin : PartialInj U → Prop)
    (hC : ∀ h', f.Extends h' → NextWin h' →
      ∀ u, (∀ i, u.1 i ∈ h'.dom) → C_A u = C_B (h'.applyTuple u)) :
    ∀ ℓ a h, GraphMoveWins G_A G_B f NextWin ℓ a h →
      (chiHat G_A C_A a ℓ ↔ chiHat G_B C_B (h.applyTuple a) ℓ) := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro a h hwin
    cases ℓ with
    | zero =>
      obtain ⟨k, hdom, hbij, heqv, hnext⟩ := (graphMoveWins_zero _ _ _ _ _ _).mp hwin
      let Φ : (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1)) →
          (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1)) :=
        fun v => (k (PartialInj.tupleSet v)).applyTuple v
      have hlabel : G_A.quotLabel C_A (Quotient.mk G_A.setoid a) =
          G_B.quotLabel C_B (Quotient.mk G_B.setoid (h.applyTuple a)) := by
        ext m
        rw [SemiGraph.mem_quotLabel_mk, SemiGraph.mem_quotLabel_mk]
        constructor
        · rintro ⟨u, hua, hm⟩
          have hu_ext := (hdom _ (PartialInj.card_tupleSet_le u)).1
          have hu_dom : ∀ i, u.1 i ∈ (k (PartialInj.tupleSet u)).dom := fun i =>
            (hdom _ (PartialInj.card_tupleSet_le u)).2 (PartialInj.mem_tupleSet u i)
          have hCu : C_A u = C_B (Φ u) := hC _ hu_ext (hnext u hua) u hu_dom
          exact ⟨Φ u, (heqv u).mpr hua, hCu ▸ hm⟩
        · rintro ⟨v, hvh, hm⟩
          obtain ⟨u, rfl⟩ := hbij.2 v
          have hua : G_A.equivRel u a := (heqv u).mp hvh
          have hu_ext := (hdom _ (PartialInj.card_tupleSet_le u)).1
          have hu_dom : ∀ i, u.1 i ∈ (k (PartialInj.tupleSet u)).dom := fun i =>
            (hdom _ (PartialInj.card_tupleSet_le u)).2 (PartialInj.mem_tupleSet u i)
          have hCu : C_A u = C_B (Φ u) := hC _ hu_ext (hnext u hua) u hu_dom
          exact ⟨u, hua, hCu.symm ▸ hm⟩
      simp only [chiHat_zero, hlabel]
    | succ ℓ' =>
      obtain ⟨k, hdom, hbij, heqv, hnext, hedge, hdeg, hcard, hstep⟩ :=
        (graphMoveWins_succ _ _ _ _ _ _ _).mp hwin
      let Φ : (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1)) →
          (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1)) :=
        fun v => (k (PartialInj.tupleSet v)).applyTuple v
      have hlabel : G_A.quotLabel C_A (Quotient.mk G_A.setoid a) =
          G_B.quotLabel C_B (Quotient.mk G_B.setoid (h.applyTuple a)) := by
        ext m
        rw [SemiGraph.mem_quotLabel_mk, SemiGraph.mem_quotLabel_mk]
        constructor
        · rintro ⟨u, hua, hm⟩
          have hu_ext := (hdom _ (PartialInj.card_tupleSet_le u)).1
          have hu_dom : ∀ i, u.1 i ∈ (k (PartialInj.tupleSet u)).dom := fun i =>
            (hdom _ (PartialInj.card_tupleSet_le u)).2 (PartialInj.mem_tupleSet u i)
          have hCu : C_A u = C_B (Φ u) := hC _ hu_ext (hnext u hua) u hu_dom
          exact ⟨Φ u, (heqv u).mpr hua, hCu ▸ hm⟩
        · rintro ⟨v, hvh, hm⟩
          obtain ⟨u, rfl⟩ := hbij.2 v
          have hua : G_A.equivRel u a := (heqv u).mp hvh
          have hu_ext := (hdom _ (PartialInj.card_tupleSet_le u)).1
          have hu_dom : ∀ i, u.1 i ∈ (k (PartialInj.tupleSet u)).dom := fun i =>
            (hdom _ (PartialInj.card_tupleSet_le u)).2 (PartialInj.mem_tupleSet u i)
          have hCu : C_A u = C_B (Φ u) := hC _ hu_ext (hnext u hua) u hu_dom
          exact ⟨u, hua, hCu.symm ▸ hm⟩
      simp only [chiHat_succ, hlabel]
      let P_A := fun v => G_A.quotEdge a v ∧ chiHat G_A C_A v (ℓ' / G_A.quotInDegree v)
      let P_B := fun w =>
        G_B.quotEdge (h.applyTuple a) w ∧ chiHat G_B C_B w (ℓ' / G_B.quotInDegree w)
      have hP_A : ∀ u v, G_A.equivRel u v → (P_A u ↔ P_A v) := by
        intro u v huv
        dsimp only [P_A]
        rw [G_A.quotEdge_congr (Relation.EqvGen.refl a) huv, G_A.quotInDegree_congr huv,
          chiHat_congr G_A C_A huv]
      have hP_B : ∀ u v, G_B.equivRel u v → (P_B u ↔ P_B v) := by
        intro u v huv
        dsimp only [P_B]
        rw [G_B.quotEdge_congr (Relation.EqvGen.refl _) huv, G_B.quotInDegree_congr huv,
          chiHat_congr G_B C_B huv]
      have hmatch : ∀ v, P_A v ↔ P_B (Φ v) := by
        intro v
        dsimp only [P_A, P_B]
        constructor
        · rintro ⟨he, hchi⟩
          refine ⟨(hedge v).mpr he, ?_⟩
          rw [hdeg v]
          have hlt : ℓ' / G_A.quotInDegree v < ℓ' + 1 :=
            Nat.lt_succ_of_le (Nat.div_le_self _ _)
          exact (ih _ hlt v _ (hstep v he)).mp hchi
        · rintro ⟨he, hchi⟩
          have heA : G_A.quotEdge a v := (hedge v).mp he
          refine ⟨heA, ?_⟩
          rw [hdeg v] at hchi
          have hlt : ℓ' / G_A.quotInDegree v < ℓ' + 1 :=
            Nat.lt_succ_of_le (Nat.div_le_self _ _)
          exact (ih _ hlt v _ (hstep v heA)).mpr hchi
      have hm_eq :
          Set.ncard {v : G_A.Quot | G_A.quotGraph.edge (Quotient.mk G_A.setoid a) v ∧
            chi G_A.quotGraph (G_A.quotLabel C_A) v (ℓ' / inDegree G_A.quotGraph v)} =
          Set.ncard {v : G_B.Quot | G_B.quotGraph.edge (Quotient.mk G_B.setoid (h.applyTuple a)) v ∧
            chi G_B.quotGraph (G_B.quotLabel C_B) v (ℓ' / inDegree G_B.quotGraph v)} := by
        have hsetA : {v : G_A.Quot | G_A.quotGraph.edge (Quotient.mk G_A.setoid a) v ∧
            chi G_A.quotGraph (G_A.quotLabel C_A) v (ℓ' / inDegree G_A.quotGraph v)} =
            {c : G_A.Quot | Quotient.lift P_A (fun _ _ hr => propext (hP_A _ _ hr)) c} := by
          ext c; induction c using Quotient.inductionOn with | h v =>
            simp only [Set.mem_ofPred_eq, SemiGraph.quotGraph_edge_mk, Quotient.lift_mk, P_A,
              chiHat_eq_chi, SemiGraph.quotInDegree_eq_inDegree]
        have hsetB : {v : G_B.Quot |
            G_B.quotGraph.edge (Quotient.mk G_B.setoid (h.applyTuple a)) v ∧
            chi G_B.quotGraph (G_B.quotLabel C_B) v (ℓ' / inDegree G_B.quotGraph v)} =
            {c : G_B.Quot | Quotient.lift P_B (fun _ _ hr => propext (hP_B _ _ hr)) c} := by
          ext c; induction c using Quotient.inductionOn with | h v =>
            simp only [Set.mem_ofPred_eq, SemiGraph.quotGraph_edge_mk, Quotient.lift_mk, P_B,
              chiHat_eq_chi, SemiGraph.quotInDegree_eq_inDegree]
        rw [hsetA, hsetB]
        exact ncard_quot_eq_of_equiv_classCard G_A G_B P_A P_B hP_A hP_B
          (Equiv.ofBijective Φ hbij) hmatch hcard
      rw [hm_eq]

/-- **Theorem `game-thm`** (`game.tex:131-134`): if Duplicator has a winning strategy in the
`q`-degree `LREC_=` game with remaining rank budget `r` from `f`, then `(U, sA, α, β)` and
`(U, sB, f ∘ α, β)` agree on all `LREC_=` formulas of rank at most `r` and iteration-degree at
most `q` whose free element variables are assigned inside `f.dom`. -/
theorem lrec_realize_iff_of_gameWins {L : Language.{u, v}} {U : Type*} [Finite U]
    (sA sB : L.Structure U) (q : ℕ) :
    ∀ {e m : ℕ} (φ : LrecFormula L e m) {r : ℕ} {f : PartialInj U}
      (_hwin : LrecGameWins sA sB q r f)
      (_hrank : φ.rank ≤ r) (_hdeg : φ.iterDeg ≤ q)
      (α : Fin e → U) (_hα : ∀ i, α i ∈ f.dom)
      (β : Fin m → Fin (Nat.card U + 1)),
      @LrecFormula.Realize L U sA e m φ α β ↔
        @LrecFormula.Realize L U sB e m φ (f.toFun ∘ α) β := by
  intro e m φ
  induction φ with
  | falsum =>
    intro _ _ _ _ _ _ _ _; exact Iff.rfl
  | eqElem t₁ t₂ =>
    intro r f hwin _ _ α hα β
    have hiso : f.IsPartialIso sA sB := (lrecGameWins_iff sA sB q r f).mp hwin |>.1
    simp only [LrecFormula.realize_eqElem]
    rw [← PartialInj.eval_map hiso t₁, ← PartialInj.eval_map hiso t₂]
    exact ⟨fun h => congrArg f.toFun h,
      fun h => f.injOn (PartialInj.eval_mem_dom hiso hα t₁)
        (PartialInj.eval_mem_dom hiso hα t₂) h⟩
  | rel R ts =>
    intro r f hwin _ _ α hα β
    have hiso : f.IsPartialIso sA sB := (lrecGameWins_iff sA sB q r f).mp hwin |>.1
    simp only [LrecFormula.realize_rel]
    have hmem : ∀ i, @ElemTerm.eval L _ U sA α (ts i) ∈ f.dom := fun i =>
      PartialInj.eval_mem_dom hiso hα (ts i)
    have hcomp : (fun i => @ElemTerm.eval L _ U sB (f.toFun ∘ α) (ts i)) =
        f.toFun ∘ (fun i => @ElemTerm.eval L _ U sA α (ts i)) := by
      funext i; exact (PartialInj.eval_map hiso (ts i)).symm
    rw [hcomp]
    exact hiso.2 R _ hmem
  | eqNum i j =>
    intro _ _ _ _ _ _ _ _; exact Iff.rfl
  | ltNum i j =>
    intro _ _ _ _ _ _ _ _; exact Iff.rfl
  | neg φ ih =>
    intro r f hwin hrank hdeg α hα β
    exact not_congr (ih hwin hrank hdeg α hα β)
  | conj φ ψ ih₁ ih₂ =>
    intro r f hwin hrank hdeg α hα β
    simp only [LrecFormula.rank_conj, LrecFormula.iterDeg_conj, max_le_iff] at hrank hdeg
    exact and_congr (ih₁ hwin hrank.1 hdeg.1 α hα β) (ih₂ hwin hrank.2 hdeg.2 α hα β)
  | exElem φ ih =>
    intro r f hwin hrank hdeg α hα β
    simp only [LrecFormula.rank_exElem, LrecFormula.iterDeg_exElem] at hrank hdeg
    have h1 : 1 ≤ r := by omega
    obtain ⟨g, hg, hstep⟩ := ((lrecGameWins_iff sA sB q r f).mp hwin).2.1 h1
    simp only [LrecFormula.realize_exElem]
    have hsnoc : ∀ x : U,
        (f.extendWith g x).toFun ∘ Fin.snoc α x = Fin.snoc (f.toFun ∘ α) (g x) := by
      intro x
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [PartialInj.extendWith]
      · simp only [Function.comp_apply, Fin.snoc_castSucc, PartialInj.extendWith]
        exact hg (hα j)
    have hdom_snoc : ∀ x : U, ∀ i, (Fin.snoc α x : Fin _ → U) i ∈ (f.extendWith g x).dom := by
      classical
      intro x i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [PartialInj.extendWith]
      · simp only [Fin.snoc_castSucc, PartialInj.extendWith]
        exact Finset.mem_insert_of_mem (hα j)
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨g x, ?_⟩
      rw [← hsnoc x]
      exact (ih (hstep x) (by omega) hdeg (Fin.snoc α x) (hdom_snoc x) β).mp hx
    · rintro ⟨y, hy⟩
      refine ⟨g.symm y, ?_⟩
      have hy' : @LrecFormula.Realize L U sB _ _ φ
          ((f.extendWith g (g.symm y)).toFun ∘ Fin.snoc α (g.symm y)) β := by
        rw [hsnoc (g.symm y), g.apply_symm_apply]
        exact hy
      exact (ih (hstep (g.symm y)) (by omega) hdeg (Fin.snoc α (g.symm y))
        (hdom_snoc (g.symm y)) β).mpr hy'
  | exNum φ ih =>
    intro r f hwin hrank hdeg α hα β
    simp only [LrecFormula.realize_exNum]
    exact exists_congr fun x => ih hwin hrank hdeg α hα (Fin.snoc β x)
  | countEq φ ν ih =>
    intro r f hwin hrank hdeg α hα β
    simp only [LrecFormula.rank_countEq, LrecFormula.iterDeg_countEq] at hrank hdeg
    have h1 : 1 ≤ r := by omega
    obtain ⟨g, hg, hstep⟩ := ((lrecGameWins_iff sA sB q r f).mp hwin).2.1 h1
    simp only [LrecFormula.realize_countEq]
    have hsnoc : ∀ x : U,
        (f.extendWith g x).toFun ∘ Fin.snoc α x = Fin.snoc (f.toFun ∘ α) (g x) := by
      intro x
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [PartialInj.extendWith]
      · simp only [Function.comp_apply, Fin.snoc_castSucc, PartialInj.extendWith]
        exact hg (hα j)
    have hdom_snoc : ∀ x : U, ∀ i, (Fin.snoc α x : Fin _ → U) i ∈ (f.extendWith g x).dom := by
      classical
      intro x i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [PartialInj.extendWith]
      · simp only [Fin.snoc_castSucc, PartialInj.extendWith]
        exact Finset.mem_insert_of_mem (hα j)
    have heq_set : g '' {x : U | @LrecFormula.Realize L U sA _ _ φ (Fin.snoc α x) β} =
        {y : U | @LrecFormula.Realize L U sB _ _ φ (Fin.snoc (f.toFun ∘ α) y) β} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← hsnoc x]
        exact (ih (hstep x) (by omega) hdeg (Fin.snoc α x) (hdom_snoc x) β).mp hx
      · intro hy
        refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
        have hy' : @LrecFormula.Realize L U sB _ _ φ
            ((f.extendWith g (g.symm y)).toFun ∘ Fin.snoc α (g.symm y)) β := by
          rw [hsnoc (g.symm y), g.apply_symm_apply]
          exact hy
        exact (ih (hstep (g.symm y)) (by omega) hdeg (Fin.snoc α (g.symm y))
          (hdom_snoc (g.symm y)) β).mpr hy'
    rw [← heq_set, Set.ncard_image_of_injective _ g.injective]
  | lrec ce cn d q' hc hd φE φSim φC we wn vr _ _ ihC =>
    intro r f hwin hrank hdeg α hα β
    simp only [LrecFormula.rank_lrec, LrecFormula.iterDeg_lrec, max_le_iff] at hrank hdeg
    have h2c : 2 * (ce + cn) ≤ r := by omega
    have hE_rank : φE.rank ≤ r - 2 * (ce + cn) := by omega
    have hSim_rank : φSim.rank ≤ r - 2 * (ce + cn) := by omega
    have hC_rank : φC.rank ≤ r - (ce + cn) := by omega
    have hq' : q' ≤ q := hdeg.1
    have hSim_deg : φSim.iterDeg ≤ q := hdeg.2.1
    have hE_deg : φE.iterDeg ≤ q := hdeg.2.2.1
    have hC_deg : φC.iterDeg ≤ q := hdeg.2.2.2
    have hiso : f.IsPartialIso sA sB := ((lrecGameWins_iff sA sB q r f).mp hwin).1
    let a₀ : (Fin ce → U) × (Fin cn → Fin (Nat.card U + 1)) :=
      (fun i => @ElemTerm.eval L _ U sA α (we i), fun i => β (wn i))
    have ha₀ : ∀ i, a₀.1 i ∈ f.dom := fun i => PartialInj.eval_mem_dom hiso hα (we i)
    have ha₀_map : f.applyTuple a₀ =
        (fun i => @ElemTerm.eval L _ U sB (f.toFun ∘ α) (we i), fun i => β (wn i)) := by
      refine Prod.ext (funext fun i => ?_) rfl
      exact PartialInj.eval_map hiso (we i)
    let ℓ₀ := encodeTuple (Nat.card U) (fun i => β (vr i))
    have hℓ₀ : ℓ₀ < (Nat.card U + 1) ^ q := by
      calc ℓ₀ < (Nat.card U + 1) ^ q' := encodeTuple_lt (Nat.card U) _
        _ ≤ (Nat.card U + 1) ^ q := Nat.pow_le_pow_right (Nat.succ_pos _) hq'
    have hgm := ((lrecGameWins_iff sA sB q r f).mp hwin).2.2 ce cn hc h2c _ _ α hα β
      φE φSim hE_rank hSim_rank hE_deg hSim_deg a₀ ha₀ ℓ₀ hℓ₀
    rw [@LrecFormula.realize_lrec L U sA, @LrecFormula.realize_lrec L U sB, ← ha₀_map]
    refine chiHat_iff_of_graphMoveWins _ _ _ _ f
      (LrecGameWins sA sB q (r - (ce + cn))) ?_ ℓ₀ a₀ f hgm
    intro h' hext hwin' u hu_dom
    ext m
    simp only [LrecFormula.mem_inducedLabel]
    refine exists_congr fun p => and_congr_right fun _ => ?_
    have happ_dom : ∀ i, Fin.append α u.1 i ∈ h'.dom := fun i =>
      Fin.addCases (fun j => by simp only [Fin.append_left]; exact hext.1 (hα j))
        (fun j => by simp only [Fin.append_right]; exact hu_dom j) i
    have happ_eq : h'.toFun ∘ Fin.append α u.1 = Fin.append (f.toFun ∘ α) (h'.applyTuple u).1 := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Function.comp_apply, Fin.append_left]
        exact hext.2 (hα j)
      · simp [PartialInj.applyTuple]
    rw [← happ_eq]
    exact ihC hwin' hC_rank hC_deg (Fin.append α u.1) happ_dom (Fin.append (Fin.append β u.2) p)

/-- Sentence corollary of Theorem `game-thm`: if Duplicator has a winning strategy in the
`q`-degree `LREC_=` game with remaining rank budget `r` from `f`, then `(U, sA)` and `(U, sB)`
agree on all `LREC_=` sentences of rank at most `r` and iteration-degree at most `q`. -/
theorem lrec_sentenceRealize_iff_of_gameWins {L : Language.{u, v}} {U : Type*} [Finite U]
    (sA sB : L.Structure U) {q r : ℕ} {f : PartialInj U}
    (hwin : LrecGameWins sA sB q r f)
    (φ : LrecSentence L) (hrank : φ.rank ≤ r) (hdeg : φ.iterDeg ≤ q) :
    @LrecFormula.SentenceRealize L φ U sA ↔ @LrecFormula.SentenceRealize L φ U sB := by
  have h := lrec_realize_iff_of_gameWins sA sB q φ hwin hrank hdeg Fin.elim0
    (fun i => Fin.elim0 i) Fin.elim0
  have hcomp : f.toFun ∘ (Fin.elim0 : Fin 0 → U) = Fin.elim0 := funext fun i => Fin.elim0 i
  simpa only [LrecFormula.sentenceRealize_iff, hcomp] using h

end Papers.arxiv_2107_05296
