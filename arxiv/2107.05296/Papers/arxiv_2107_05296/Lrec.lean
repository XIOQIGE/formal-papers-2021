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

public import CslibFrontier.Logics.FirstOrder.Operator.LeastFixedPoint
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
public import Mathlib.ModelTheory.Semantics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Logic `LREC_=`, Semi-Graphs, and the Path Systems Problem in `LFP`

This module formalizes Section 2 (`preliminaries.tex`,
`arXiv:2107.05296`) of Dawar and Ferreira Santos, *Separating LREC from LFP*:
number-tuple encoding, directed graphs and semi-graphs, the logarithmic recursion numeric queries
`chi` and `chiHat`, the two-sorted syntax and semantics of `LREC_=` (Definition `def:lrec-syntax`)
together with its rank and iteration-degree parameters, the Path Systems Problem (`PSP`), and a
verified `Cslib.Logic.FO.LFP` sentence defining `PSP`.

## Main definitions

* `Papers.arxiv_2107_05296.encodeTuple`, `decodeTuple`: base-`(n + 1)` encoding of number tuples.
* `Papers.arxiv_2107_05296.DirectedGraph`, `SemiGraph`, `chi`, `chiHat`: labelled (semi-)graphs
  and the logarithmic recursion queries `χ` and `χ̂`.
* `Papers.arxiv_2107_05296.ElemTerm`, `LrecFormula`, `LrecSentence`: syntax, semantics, rank,
  and iteration-degree of `LREC_=`.
* `Papers.arxiv_2107_05296.pspLanguage`, `upwardClosure`, `IsPositivePSP`, `pspLfpSentence`:
  the Path Systems Problem and its `FO(LFP)` defining sentence.

## Main results

* `Papers.arxiv_2107_05296.encodeTuple_lt`, `encodeTuple_decodeTuple`: bijection between
  `Fin q → Fin (n + 1)` and `{m | m < (n + 1) ^ q}`.
* `Papers.arxiv_2107_05296.chi_zero`, `chi_succ`: recursive characterization of `χ`.
* `Papers.arxiv_2107_05296.pspLfpSentence_realize_iff`: `PSP` is definable in
  `Cslib.Logic.FO.LFP`.
-/

public section

namespace Papers.arxiv_2107_05296

universe u v

open FirstOrder Language Structure

/-! ### Base-`(n + 1)` encoding of number tuples (`preliminaries.tex:41-42`) -/

/-- Base-`(n + 1)` encoding `⟨r₁, ..., r_q⟩ = ∑ i, (n + 1) ^ i * r_i` of a `q`-tuple of numbers
in `{0, ..., n}`. -/
@[expose] def encodeTuple (n : ℕ) {q : ℕ} (s : Fin q → Fin (n + 1)) : ℕ :=
  ∑ i : Fin q, (n + 1) ^ i.val * (s i).val

theorem encodeTuple_eq_sum (n : ℕ) {q : ℕ} (s : Fin q → Fin (n + 1)) :
    encodeTuple n s = ∑ i : Fin q, (n + 1) ^ i.val * (s i).val := rfl

theorem encodeTuple_fin_one (n : ℕ) (s : Fin 1 → Fin (n + 1)) :
    encodeTuple n s = (s 0).val := by
  simp [encodeTuple]

/-- Inverse base-`(n + 1)` decoding of a natural number `m < (n + 1) ^ q`. -/
@[expose] def decodeTuple (n q m : ℕ) : Fin q → Fin (n + 1) :=
  fun i => ⟨(m / (n + 1) ^ i.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

theorem encodeTuple_lt (n : ℕ) {q : ℕ} (s : Fin q → Fin (n + 1)) :
    encodeTuple n s < (n + 1) ^ q := by
  induction q with
  | zero => simp [encodeTuple]
  | succ q ih =>
    simp only [encodeTuple, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hprev : ∑ i : Fin q, (n + 1) ^ i.val * (s i.castSucc).val < (n + 1) ^ q :=
      ih (fun i => s i.castSucc)
    have hlast : (s (Fin.last q)).val ≤ n := Nat.lt_succ_iff.mp (s (Fin.last q)).isLt
    have hpow : (n + 1) ^ (q + 1) = (n + 1) ^ q + (n + 1) ^ q * n := by
      rw [pow_succ, mul_add, mul_one, add_comm]
    have hmul : (n + 1) ^ q * (s (Fin.last q)).val ≤ (n + 1) ^ q * n :=
      Nat.mul_le_mul_left _ hlast
    omega

theorem encodeTuple_decodeTuple (n q m : ℕ) (hm : m < (n + 1) ^ q) :
    encodeTuple n (decodeTuple n q m) = m := by
  induction q generalizing m with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hm
    subst hm
    simp [encodeTuple]
  | succ q ih =>
    simp only [encodeTuple, decodeTuple, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hdiv_lt : m / (n + 1) ^ q < n + 1 := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (Nat.succ_pos n) q)]
      simpa [pow_succ, mul_comm] using hm
    have hmod_lt : m % (n + 1) ^ q < (n + 1) ^ q :=
      Nat.mod_lt m (pow_pos (Nat.succ_pos n) q)
    have hprev : ∑ i : Fin q, (n + 1) ^ i.val * ((m / (n + 1) ^ i.val) % (n + 1)) =
        m % (n + 1) ^ q := by
      have hih := ih (m % (n + 1) ^ q) hmod_lt
      simp only [encodeTuple, decodeTuple] at hih
      rw [← hih]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hpow_dvd : (n + 1) ^ i.val ∣ (n + 1) ^ q := pow_dvd_pow (n + 1) (Nat.le_of_lt i.isLt)
      have hmul_eq : (n + 1) ^ q = (n + 1) ^ i.val * (n + 1) ^ (q - i.val) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt i.isLt)]
      have hdiv_mod : (m % (n + 1) ^ q) / (n + 1) ^ i.val =
          (m / (n + 1) ^ i.val) % (n + 1) ^ (q - i.val) := by
        rw [hmul_eq, Nat.mod_mul_right_div_self]
      rw [hdiv_mod]
      have hqsub : 1 ≤ q - i.val := by omega
      have hdvd2 : (n + 1) ∣ (n + 1) ^ (q - i.val) := dvd_pow_self (n + 1) (by omega)
      exact (Nat.mod_mod_of_dvd _ hdvd2).symm
    rw [hprev, Nat.mod_eq_of_lt hdiv_lt, add_comm, Nat.div_add_mod]

/-! ### Directed graphs, semi-graphs, `χ`, and `χ̂` (`preliminaries.tex:101-137`) -/

/-- A directed graph on vertex type `V`. -/
@[ext]
structure DirectedGraph (V : Type*) where
  /-- Directed edge relation `E(u, v)`. -/
  edge : V → V → Prop

/-- In-degree `|E v|` of a vertex `v` in a directed graph `G`. -/
@[expose] noncomputable def inDegree {V : Type*} (G : DirectedGraph V) (v : V) : ℕ :=
  Set.ncard {u : V | G.edge u v}

theorem inDegree_eq_ncard {V : Type*} (G : DirectedGraph V) (v : V) :
    inDegree G v = Set.ncard {u : V | G.edge u v} := rfl

/-- Auxiliary recursion for the logarithmic recursion query `χ(G, C)`. -/
noncomputable def chiAux {V : Type*} (G : DirectedGraph V) (C : V → Set ℕ) : ℕ → V → Prop
  | 0, u => 0 ∈ C u
  | n + 1, u =>
      Set.ncard {v : V | G.edge u v ∧ chiAux G C (n / inDegree G v) v} ∈ C u
termination_by n _ => n
decreasing_by
  exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

/-- The unary numeric query `χ(G, C) ⊆ V × ℕ` (`preliminaries.tex:111`):
`(u, 0) ∈ χ(G, C) ↔ 0 ∈ C(u)`, and
`(u, ℓ + 1) ∈ χ(G, C) ↔ |{v ∈ uE | (v, ⌊ℓ / |Ev|⌋) ∈ χ(G, C)}| ∈ C(u)`. -/
noncomputable def chi {V : Type*} (G : DirectedGraph V) (C : V → Set ℕ) (u : V) (ℓ : ℕ) : Prop :=
  chiAux G C ℓ u

theorem chi_zero {V : Type*} (G : DirectedGraph V) (C : V → Set ℕ) (u : V) :
    chi G C u 0 ↔ 0 ∈ C u := by
  simp [chi, chiAux]

theorem chi_succ {V : Type*} (G : DirectedGraph V) (C : V → Set ℕ) (u : V) (ℓ : ℕ) :
    chi G C u (ℓ + 1) ↔
      Set.ncard {v : V | G.edge u v ∧ chi G C v (ℓ / inDegree G v)} ∈ C u := by
  simp only [chi]
  rw [chiAux]

/-- A semi-graph `G = (V, E, ~)` (`preliminaries.tex:121-123`). -/
@[ext]
structure SemiGraph (V : Type*) where
  /-- Directed edge relation `E`. -/
  edge : V → V → Prop
  /-- Binary relation `~` whose equivalence closure defines the quotient. -/
  sim : V → V → Prop

namespace SemiGraph

/-- Equivalence closure `≅` (reflexive symmetric transitive closure of `~`). -/
@[expose] def equivRel {V : Type*} (G : SemiGraph V) : V → V → Prop :=
  Relation.EqvGen G.sim

/-- The `Setoid` on `V` induced by `G.equivRel`. -/
@[expose] def setoid {V : Type*} (G : SemiGraph V) : Setoid V where
  r := G.equivRel
  iseqv := Relation.EqvGen.is_equivalence G.sim

/-- The quotient vertex set `V / ≅`. -/
abbrev Quot {V : Type*} (G : SemiGraph V) := Quotient G.setoid

/-- Quotient edge relation `[E]` lifted to raw vertices:
`(a, b) ∈ [E]` iff `∃ a' ≅ a, b' ≅ b` with `(a', b') ∈ E`. -/
@[expose] def quotEdge {V : Type*} (G : SemiGraph V) (a b : V) : Prop :=
  ∃ a' b', G.equivRel a a' ∧ G.equivRel b b' ∧ G.edge a' b'

theorem quotEdge_congr {V : Type*} (G : SemiGraph V) {a₁ a₂ b₁ b₂ : V}
    (ha : G.equivRel a₁ a₂) (hb : G.equivRel b₁ b₂) :
    G.quotEdge a₁ b₁ ↔ G.quotEdge a₂ b₂ := by
  constructor
  · rintro ⟨a', b', ha', hb', he⟩
    exact ⟨a', b', Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ha) ha',
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hb) hb', he⟩
  · rintro ⟨a', b', ha', hb', he⟩
    exact ⟨a', b', Relation.EqvGen.trans _ _ _ ha ha',
      Relation.EqvGen.trans _ _ _ hb hb', he⟩

/-- The quotient directed graph `[G] = (V / ≅, [E])`. -/
def quotGraph {V : Type*} (G : SemiGraph V) : DirectedGraph G.Quot where
  edge := Quotient.lift₂ G.quotEdge fun _ _ _ _ ha hb => propext (G.quotEdge_congr ha hb)

theorem quotGraph_edge_mk {V : Type*} (G : SemiGraph V) (a b : V) :
    G.quotGraph.edge (Quotient.mk G.setoid a) (Quotient.mk G.setoid b) ↔ G.quotEdge a b :=
  Iff.rfl

/-- Quotient labelling `Ĉ([v]) = ⋃_{u ≅ v} C(u)`. -/
def quotLabel {V : Type*} (G : SemiGraph V) (C : V → Set ℕ) : G.Quot → Set ℕ :=
  Quotient.lift (fun v => {m | ∃ u, G.equivRel u v ∧ m ∈ C u}) fun _ _ hab => by
    ext m
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨u, hu, hm⟩ => ⟨u, Relation.EqvGen.trans _ _ _ hu hab, hm⟩,
      fun ⟨u, hu, hm⟩ => ⟨u, Relation.EqvGen.trans _ _ _ hu (Relation.EqvGen.symm _ _ hab), hm⟩⟩

theorem mem_quotLabel_mk {V : Type*} (G : SemiGraph V) (C : V → Set ℕ) (v : V) (m : ℕ) :
    m ∈ G.quotLabel C (Quotient.mk G.setoid v) ↔ ∃ u, G.equivRel u v ∧ m ∈ C u :=
  Iff.rfl

/-- In-degree `|[E] v|` of the equivalence class `[v]` in the quotient graph `[G]`. -/
@[expose] noncomputable def quotInDegree {V : Type*} (G : SemiGraph V) (v : V) : ℕ :=
  inDegree G.quotGraph (Quotient.mk G.setoid v)

theorem quotInDegree_eq_inDegree {V : Type*} (G : SemiGraph V) (v : V) :
    G.quotInDegree v = inDegree G.quotGraph (Quotient.mk G.setoid v) := rfl

theorem quotInDegree_congr {V : Type*} (G : SemiGraph V) {u v : V} (h : G.equivRel u v) :
    G.quotInDegree u = G.quotInDegree v := by
  simp only [quotInDegree]
  rw [Quotient.sound h]

/-- Cardinality of the `≅`-equivalence class of `v`. -/
@[expose] noncomputable def classCard {V : Type*} (G : SemiGraph V) (v : V) : ℕ :=
  Set.ncard {u : V | G.equivRel u v}

theorem classCard_eq_ncard {V : Type*} (G : SemiGraph V) (v : V) :
    G.classCard v = Set.ncard {u : V | G.equivRel u v} := rfl

theorem classCard_congr {V : Type*} (G : SemiGraph V) {u v : V} (h : G.equivRel u v) :
    G.classCard u = G.classCard v := by
  simp only [classCard]
  congr 1
  ext w
  exact ⟨fun hw => Relation.EqvGen.trans _ _ _ hw h,
    fun hw => Relation.EqvGen.trans _ _ _ hw (Relation.EqvGen.symm _ _ h)⟩

theorem classCard_pos {V : Type*} [Finite V] (G : SemiGraph V) (v : V) : 0 < G.classCard v :=
  Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v, Relation.EqvGen.refl v⟩

end SemiGraph

/-- The unary numeric query `χ̂(G, C)` on a labelled semi-graph (`preliminaries.tex:135-136`). -/
@[expose] noncomputable def chiHat {V : Type*} (G : SemiGraph V) (C : V → Set ℕ)
    (u : V) (ℓ : ℕ) : Prop :=
  chi G.quotGraph (G.quotLabel C) (Quotient.mk G.setoid u) ℓ

theorem chiHat_eq_chi {V : Type*} (G : SemiGraph V) (C : V → Set ℕ) (u : V) (ℓ : ℕ) :
    chiHat G C u ℓ ↔ chi G.quotGraph (G.quotLabel C) (Quotient.mk G.setoid u) ℓ :=
  Iff.rfl

theorem chiHat_zero {V : Type*} (G : SemiGraph V) (C : V → Set ℕ) (u : V) :
    chiHat G C u 0 ↔ 0 ∈ G.quotLabel C (Quotient.mk G.setoid u) :=
  chi_zero G.quotGraph (G.quotLabel C) (Quotient.mk G.setoid u)

theorem chiHat_succ {V : Type*} (G : SemiGraph V) (C : V → Set ℕ) (u : V) (ℓ : ℕ) :
    chiHat G C u (ℓ + 1) ↔
      Set.ncard {v : G.Quot | G.quotGraph.edge (Quotient.mk G.setoid u) v ∧
        chi G.quotGraph (G.quotLabel C) v (ℓ / inDegree G.quotGraph v)} ∈
      G.quotLabel C (Quotient.mk G.setoid u) :=
  chi_succ G.quotGraph (G.quotLabel C) (Quotient.mk G.setoid u) ℓ

theorem chiHat_congr {V : Type*} (G : SemiGraph V) (C : V → Set ℕ) {u v : V}
    (h : G.equivRel u v) (ℓ : ℕ) : chiHat G C u ℓ ↔ chiHat G C v ℓ := by
  simp only [chiHat]
  rw [Quotient.sound h]

/-! ### Two-sorted syntax and semantics of `LREC_=` (`preliminaries.tex:147-165`) -/

/-- Element terms over a relational-with-constants vocabulary `L` with `e` free element
variables. -/
inductive ElemTerm (L : Language.{u, v}) (e : ℕ) : Type u
  | var : Fin e → ElemTerm L e
  | const : L.Constants → ElemTerm L e

/-- Evaluate an element term in an `L`-structure `M` under element assignment `α`. -/
@[expose] def ElemTerm.eval {L : Language.{u, v}} {e : ℕ} {M : Type*} [L.Structure M]
    (α : Fin e → M) : ElemTerm L e → M
  | .var i => α i
  | .const c => funMap c Fin.elim0

theorem ElemTerm.eval_var {L : Language.{u, v}} {e : ℕ} {M : Type*} [L.Structure M]
    (α : Fin e → M) (i : Fin e) : (ElemTerm.var (L := L) i).eval α = α i := rfl

theorem ElemTerm.eval_const {L : Language.{u, v}} {e : ℕ} {M : Type*} [L.Structure M]
    (α : Fin e → M) (c : L.Constants) :
    (ElemTerm.const (e := e) c).eval α = funMap c Fin.elim0 := rfl

/-- **Definition `def:lrec-syntax`** (`preliminaries.tex:147-151`): formulas of `LREC_=[L]`
with `e` free element variables and `m` free number variables. -/
inductive LrecFormula (L : Language.{u, v}) : ℕ → ℕ → Type (max u v)
  | falsum {e m : ℕ} : LrecFormula L e m
  | eqElem {e m : ℕ} : ElemTerm L e → ElemTerm L e → LrecFormula L e m
  | rel {e m a : ℕ} : L.Relations a → (Fin a → ElemTerm L e) → LrecFormula L e m
  | eqNum {e m : ℕ} : Fin m → Fin m → LrecFormula L e m
  | ltNum {e m : ℕ} : Fin m → Fin m → LrecFormula L e m
  | neg {e m : ℕ} : LrecFormula L e m → LrecFormula L e m
  | conj {e m : ℕ} : LrecFormula L e m → LrecFormula L e m → LrecFormula L e m
  | exElem {e m : ℕ} : LrecFormula L (e + 1) m → LrecFormula L e m
  | exNum {e m : ℕ} : LrecFormula L e (m + 1) → LrecFormula L e m
  | countEq {e m : ℕ} : LrecFormula L (e + 1) m → Fin m → LrecFormula L e m
  | lrec {e m : ℕ} (ce cn d q : ℕ) (hc : 0 < ce + cn) (hd : d ≤ ce + cn)
      (φE : LrecFormula L (e + ce + ce) (m + cn + cn))
      (φSim : LrecFormula L (e + ce + ce) (m + cn + cn))
      (φC : LrecFormula L (e + ce) (m + cn + d))
      (we : Fin ce → ElemTerm L e)
      (wn : Fin cn → Fin m)
      (vr : Fin q → Fin m) : LrecFormula L e m

/-- A sentence of `LREC_=[L]` has no free element or number variables. -/
abbrev LrecSentence (L : Language.{u, v}) := LrecFormula L 0 0

namespace LrecFormula

/-- Derived truth formula `⊤`. -/
@[expose] def verum {L : Language.{u, v}} {e m : ℕ} : LrecFormula L e m :=
  .neg .falsum

/-- Derived disjunction `φ ∨ ψ`. -/
@[expose] def disj {L : Language.{u, v}} {e m : ℕ} (φ ψ : LrecFormula L e m) : LrecFormula L e m :=
  .neg (.conj (.neg φ) (.neg ψ))

/-- Derived universal element quantifier `∀ x, φ`. -/
@[expose] def allElem {L : Language.{u, v}} {e m : ℕ} (φ : LrecFormula L (e + 1) m) :
    LrecFormula L e m :=
  .neg (.exElem (.neg φ))

/-- Rank of an `LREC_=` formula (`preliminaries.tex:157-164`). -/
@[expose] def rank {L : Language.{u, v}} : ∀ {e m : ℕ}, LrecFormula L e m → ℕ
  | _, _, .falsum => 0
  | _, _, .eqElem _ _ => 0
  | _, _, .rel _ _ => 0
  | _, _, .eqNum _ _ => 0
  | _, _, .ltNum _ _ => 0
  | _, _, .neg φ => φ.rank
  | _, _, .conj φ ψ => max φ.rank ψ.rank
  | _, _, .exElem φ => φ.rank + 1
  | _, _, .exNum φ => φ.rank
  | _, _, .countEq φ _ => φ.rank + 1
  | _, _, .lrec ce cn d _ _ _ φE φSim φC _ _ _ =>
    max (2 * (ce + cn) + φSim.rank)
      (max (2 * (ce + cn) + φE.rank) ((ce + cn) + d + φC.rank))

/-- Iteration-degree of an `LREC_=` formula (`preliminaries.tex:157-164`). -/
@[expose] def iterDeg {L : Language.{u, v}} : ∀ {e m : ℕ}, LrecFormula L e m → ℕ
  | _, _, .falsum => 0
  | _, _, .eqElem _ _ => 0
  | _, _, .rel _ _ => 0
  | _, _, .eqNum _ _ => 0
  | _, _, .ltNum _ _ => 0
  | _, _, .neg φ => φ.iterDeg
  | _, _, .conj φ ψ => max φ.iterDeg ψ.iterDeg
  | _, _, .exElem φ => φ.iterDeg
  | _, _, .exNum φ => φ.iterDeg
  | _, _, .countEq φ _ => φ.iterDeg
  | _, _, .lrec _ _ _ q _ _ φE φSim φC _ _ _ =>
    max q (max φSim.iterDeg (max φE.iterDeg φC.iterDeg))

/-- Semantics of `LREC_=` formulas in an `L`-structure `M` with number domain
`Fin (Nat.card M + 1)` (`preliminaries.tex:153`). -/
@[expose] noncomputable def Realize {L : Language.{u, v}} {M : Type*} [L.Structure M] :
    ∀ {e m : ℕ}, LrecFormula L e m → (Fin e → M) → (Fin m → Fin (Nat.card M + 1)) → Prop
  | _, _, .falsum, _, _ => False
  | _, _, .eqElem t₁ t₂, α, _ => t₁.eval α = t₂.eval α
  | _, _, .rel R ts, α, _ => RelMap R (fun i => (ts i).eval α)
  | _, _, .eqNum i j, _, β => β i = β j
  | _, _, .ltNum i j, _, β => β i < β j
  | _, _, .neg φ, α, β => ¬ φ.Realize α β
  | _, _, .conj φ ψ, α, β => φ.Realize α β ∧ ψ.Realize α β
  | _, _, .exElem φ, α, β => ∃ x : M, φ.Realize (Fin.snoc α x) β
  | _, _, .exNum φ, α, β => ∃ r : Fin (Nat.card M + 1), φ.Realize α (Fin.snoc β r)
  | _, _, .countEq φ ν, α, β => Set.ncard {x : M | φ.Realize (Fin.snoc α x) β} = (β ν).val
  | _, _, .lrec ce cn d _ _ _ φE φSim φC we wn vr, α, β =>
    let G : SemiGraph ((Fin ce → M) × (Fin cn → Fin (Nat.card M + 1))) := {
      edge := fun u v => φE.Realize (Fin.append (Fin.append α u.1) v.1)
        (Fin.append (Fin.append β u.2) v.2)
      sim := fun u v => φSim.Realize (Fin.append (Fin.append α u.1) v.1)
        (Fin.append (Fin.append β u.2) v.2)
    }
    let C : ((Fin ce → M) × (Fin cn → Fin (Nat.card M + 1))) → Set ℕ := fun u =>
      {k | ∃ p : Fin d → Fin (Nat.card M + 1),
        encodeTuple (Nat.card M) p = k ∧
        φC.Realize (Fin.append α u.1) (Fin.append (Fin.append β u.2) p)}
    chiHat G C (fun i => (we i).eval α, fun i => β (wn i))
      (encodeTuple (Nat.card M) (fun i => β (vr i)))

/-- The semi-graph induced in `(M, α, β)` by a pair of `LREC_=` formulas `(φE, φSim)`. -/
@[expose] def inducedSemiGraph {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m ce cn : ℕ} (φE φSim : LrecFormula L (e + ce + ce) (m + cn + cn))
    (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    SemiGraph ((Fin ce → M) × (Fin cn → Fin (Nat.card M + 1))) where
  edge u v := φE.Realize (Fin.append (Fin.append α u.1) v.1) (Fin.append (Fin.append β u.2) v.2)
  sim u v := φSim.Realize (Fin.append (Fin.append α u.1) v.1) (Fin.append (Fin.append β u.2) v.2)

/-- The vertex labelling induced in `(M, α, β)` by an `LREC_=` formula `φC`. -/
@[expose] def inducedLabel {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m ce cn d : ℕ} (φC : LrecFormula L (e + ce) (m + cn + d))
    (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    ((Fin ce → M) × (Fin cn → Fin (Nat.card M + 1))) → Set ℕ :=
  fun u =>
    {k | ∃ p : Fin d → Fin (Nat.card M + 1),
      encodeTuple (Nat.card M) p = k ∧
      φC.Realize (Fin.append α u.1) (Fin.append (Fin.append β u.2) p)}

theorem realize_lrec {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m ce cn d q : ℕ} (hc : 0 < ce + cn) (hd : d ≤ ce + cn)
    (φE φSim : LrecFormula L (e + ce + ce) (m + cn + cn))
    (φC : LrecFormula L (e + ce) (m + cn + d))
    (we : Fin ce → ElemTerm L e) (wn : Fin cn → Fin m) (vr : Fin q → Fin m)
    (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    (LrecFormula.lrec ce cn d q hc hd φE φSim φC we wn vr).Realize α β ↔
      chiHat (inducedSemiGraph φE φSim α β) (inducedLabel φC α β)
        (fun i => (we i).eval α, fun i => β (wn i))
        (encodeTuple (Nat.card M) (fun i => β (vr i))) :=
  Iff.rfl

theorem realize_verum {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m : ℕ} (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    (verum (L := L)).Realize α β ↔ True := by
  simp [verum, Realize]

theorem realize_disj {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m : ℕ} (φ ψ : LrecFormula L e m) (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    (disj φ ψ).Realize α β ↔ φ.Realize α β ∨ ψ.Realize α β := by
  simp only [disj, Realize]
  tauto

theorem realize_allElem {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m : ℕ} (φ : LrecFormula L (e + 1) m) (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    (allElem φ).Realize α β ↔ ∀ x : M, φ.Realize (Fin.snoc α x) β := by
  simp only [allElem, Realize]
  push Not
  rfl

/-- Sentence satisfaction in an `L`-structure `M`. -/
@[expose] def SentenceRealize {L : Language.{u, v}} (φ : LrecSentence L)
    (M : Type*) [L.Structure M] : Prop :=
  φ.Realize (M := M) Fin.elim0 Fin.elim0

theorem sentenceRealize_iff {L : Language.{u, v}} (φ : LrecSentence L)
    (M : Type*) [L.Structure M] :
    φ.SentenceRealize M ↔ φ.Realize (M := M) Fin.elim0 Fin.elim0 := Iff.rfl

theorem rank_falsum {L : Language.{u, v}} {e m : ℕ} :
    (falsum (L := L) (e := e) (m := m)).rank = 0 := rfl

theorem rank_eqElem {L : Language.{u, v}} {e m : ℕ} (t₁ t₂ : ElemTerm L e) :
    (eqElem (m := m) t₁ t₂).rank = 0 := rfl

theorem rank_rel {L : Language.{u, v}} {e m a : ℕ} (R : L.Relations a)
    (ts : Fin a → ElemTerm L e) : (rel (m := m) R ts).rank = 0 := rfl

theorem rank_eqNum {L : Language.{u, v}} {e m : ℕ} (i j : Fin m) :
    (eqNum (L := L) (e := e) i j).rank = 0 := rfl

theorem rank_ltNum {L : Language.{u, v}} {e m : ℕ} (i j : Fin m) :
    (ltNum (L := L) (e := e) i j).rank = 0 := rfl

theorem rank_neg {L : Language.{u, v}} {e m : ℕ} (φ : LrecFormula L e m) :
    φ.neg.rank = φ.rank := rfl

theorem rank_conj {L : Language.{u, v}} {e m : ℕ} (φ ψ : LrecFormula L e m) :
    (φ.conj ψ).rank = max φ.rank ψ.rank := rfl

theorem rank_exElem {L : Language.{u, v}} {e m : ℕ} (φ : LrecFormula L (e + 1) m) :
    φ.exElem.rank = φ.rank + 1 := rfl

theorem rank_exNum {L : Language.{u, v}} {e m : ℕ} (φ : LrecFormula L e (m + 1)) :
    φ.exNum.rank = φ.rank := rfl

theorem rank_countEq {L : Language.{u, v}} {e m : ℕ} (φ : LrecFormula L (e + 1) m) (ν : Fin m) :
    (φ.countEq ν).rank = φ.rank + 1 := rfl

theorem rank_lrec {L : Language.{u, v}} {e m : ℕ} (ce cn d q : ℕ) (hc : 0 < ce + cn)
    (hd : d ≤ ce + cn) (φE φSim : LrecFormula L (e + ce + ce) (m + cn + cn))
    (φC : LrecFormula L (e + ce) (m + cn + d)) (we : Fin ce → ElemTerm L e)
    (wn : Fin cn → Fin m) (vr : Fin q → Fin m) :
    (lrec ce cn d q hc hd φE φSim φC we wn vr).rank =
      max (2 * (ce + cn) + φSim.rank)
        (max (2 * (ce + cn) + φE.rank) ((ce + cn) + d + φC.rank)) := rfl

theorem rank_verum {L : Language.{u, v}} {e m : ℕ} :
    (verum (L := L) (e := e) (m := m)).rank = 0 := rfl

theorem rank_disj {L : Language.{u, v}} {e m : ℕ} (φ ψ : LrecFormula L e m) :
    (disj φ ψ).rank = max φ.rank ψ.rank := rfl

theorem iterDeg_falsum {L : Language.{u, v}} {e m : ℕ} :
    (falsum (L := L) (e := e) (m := m)).iterDeg = 0 := rfl

theorem iterDeg_eqElem {L : Language.{u, v}} {e m : ℕ} (t₁ t₂ : ElemTerm L e) :
    (eqElem (m := m) t₁ t₂).iterDeg = 0 := rfl

theorem iterDeg_rel {L : Language.{u, v}} {e m a : ℕ} (R : L.Relations a)
    (ts : Fin a → ElemTerm L e) : (rel (m := m) R ts).iterDeg = 0 := rfl

theorem iterDeg_eqNum {L : Language.{u, v}} {e m : ℕ} (i j : Fin m) :
    (eqNum (L := L) (e := e) i j).iterDeg = 0 := rfl

theorem iterDeg_ltNum {L : Language.{u, v}} {e m : ℕ} (i j : Fin m) :
    (ltNum (L := L) (e := e) i j).iterDeg = 0 := rfl

theorem iterDeg_neg {L : Language.{u, v}} {e m : ℕ} (φ : LrecFormula L e m) :
    φ.neg.iterDeg = φ.iterDeg := rfl

theorem iterDeg_conj {L : Language.{u, v}} {e m : ℕ} (φ ψ : LrecFormula L e m) :
    (φ.conj ψ).iterDeg = max φ.iterDeg ψ.iterDeg := rfl

theorem iterDeg_exElem {L : Language.{u, v}} {e m : ℕ} (φ : LrecFormula L (e + 1) m) :
    φ.exElem.iterDeg = φ.iterDeg := rfl

theorem iterDeg_exNum {L : Language.{u, v}} {e m : ℕ} (φ : LrecFormula L e (m + 1)) :
    φ.exNum.iterDeg = φ.iterDeg := rfl

theorem iterDeg_countEq {L : Language.{u, v}} {e m : ℕ} (φ : LrecFormula L (e + 1) m) (ν : Fin m) :
    (φ.countEq ν).iterDeg = φ.iterDeg := rfl

theorem iterDeg_lrec {L : Language.{u, v}} {e m : ℕ} (ce cn d q : ℕ) (hc : 0 < ce + cn)
    (hd : d ≤ ce + cn) (φE φSim : LrecFormula L (e + ce + ce) (m + cn + cn))
    (φC : LrecFormula L (e + ce) (m + cn + d)) (we : Fin ce → ElemTerm L e)
    (wn : Fin cn → Fin m) (vr : Fin q → Fin m) :
    (lrec ce cn d q hc hd φE φSim φC we wn vr).iterDeg =
      max q (max φSim.iterDeg (max φE.iterDeg φC.iterDeg)) := rfl

theorem iterDeg_verum {L : Language.{u, v}} {e m : ℕ} :
    (verum (L := L) (e := e) (m := m)).iterDeg = 0 := rfl

theorem iterDeg_disj {L : Language.{u, v}} {e m : ℕ} (φ ψ : LrecFormula L e m) :
    (disj φ ψ).iterDeg = max φ.iterDeg ψ.iterDeg := rfl

theorem realize_eqElem {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m : ℕ} (t₁ t₂ : ElemTerm L e) (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    (eqElem (m := m) t₁ t₂).Realize α β ↔ t₁.eval α = t₂.eval α := Iff.rfl

theorem realize_rel {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m a : ℕ} (R : L.Relations a) (ts : Fin a → ElemTerm L e) (α : Fin e → M)
    (β : Fin m → Fin (Nat.card M + 1)) :
    (rel (m := m) R ts).Realize α β ↔ RelMap R (fun i => (ts i).eval α) := Iff.rfl

theorem realize_eqNum {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m : ℕ} (i j : Fin m) (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    (eqNum (L := L) (e := e) i j).Realize α β ↔ β i = β j := Iff.rfl

theorem realize_ltNum {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m : ℕ} (i j : Fin m) (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    (ltNum (L := L) (e := e) i j).Realize α β ↔ β i < β j := Iff.rfl

theorem realize_neg {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m : ℕ} (φ : LrecFormula L e m) (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    φ.neg.Realize α β ↔ ¬ φ.Realize α β := Iff.rfl

theorem realize_conj {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m : ℕ} (φ ψ : LrecFormula L e m) (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    (φ.conj ψ).Realize α β ↔ φ.Realize α β ∧ ψ.Realize α β := Iff.rfl

theorem realize_exElem {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m : ℕ} (φ : LrecFormula L (e + 1) m) (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    φ.exElem.Realize α β ↔ ∃ x : M, φ.Realize (Fin.snoc α x) β := Iff.rfl

theorem realize_exNum {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m : ℕ} (φ : LrecFormula L e (m + 1)) (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    φ.exNum.Realize α β ↔ ∃ r : Fin (Nat.card M + 1), φ.Realize α (Fin.snoc β r) := Iff.rfl

theorem realize_countEq {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m : ℕ} (φ : LrecFormula L (e + 1) m) (ν : Fin m) (α : Fin e → M)
    (β : Fin m → Fin (Nat.card M + 1)) :
    (φ.countEq ν).Realize α β ↔ Set.ncard {x : M | φ.Realize (Fin.snoc α x) β} = (β ν).val :=
  Iff.rfl

theorem mem_inducedLabel {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {e m ce cn d : ℕ} (φC : LrecFormula L (e + ce) (m + cn + d))
    (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1))
    (u : (Fin ce → M) × (Fin cn → Fin (Nat.card M + 1))) (k : ℕ) :
    k ∈ inducedLabel φC α β u ↔
      ∃ p : Fin d → Fin (Nat.card M + 1),
        encodeTuple (Nat.card M) p = k ∧
        φC.Realize (Fin.append α u.1) (Fin.append (Fin.append β u.2) p) :=
  Iff.rfl

end LrecFormula

/-! ### The Path Systems Problem (`PSP`) and `FO(LFP)` definability (`preliminaries.tex:168-181`) -/

/-- The vocabulary of the Path Systems Problem (`PSP`): a ternary relation `R`, a unary relation
`S`, and a constant `t`. -/
@[expose] def pspLanguage : Language.{0, 0} where
  Functions
    | 0 => PUnit
    | _ + 1 => PEmpty
  Relations
    | 1 => PUnit
    | 3 => PUnit
    | _ => PEmpty

/-- The constant symbol `t` of `pspLanguage`. -/
@[expose] def pspTarget : pspLanguage.Constants := PUnit.unit

/-- The unary source relation symbol `S` of `pspLanguage`. -/
@[expose] def pspSource : pspLanguage.Relations 1 := PUnit.unit

/-- The ternary transition relation symbol `R` of `pspLanguage`. -/
@[expose] def pspRel : pspLanguage.Relations 3 := PUnit.unit

/-- Upward closure of `S` under `R` in a `pspLanguage`-structure `M` (`preliminaries.tex:171`):
the smallest set containing `S` such that `a, b ∈ Y` and `R(a, b, c)` imply `c ∈ Y`. -/
inductive UpwardClosure (M : Type*) [pspLanguage.Structure M] : M → Prop
  | base {u : M} : RelMap pspSource ![u] → UpwardClosure M u
  | step {a b c : M} : UpwardClosure M a → UpwardClosure M b → RelMap pspRel ![a, b, c] →
      UpwardClosure M c

/-- A `pspLanguage`-structure `M` is a positive instance of `PSP` iff `t^M` lies in the upward
closure of `S^M` (`preliminaries.tex:173`). -/
@[expose] def IsPositivePSP (M : Type*) [pspLanguage.Structure M] : Prop :=
  UpwardClosure M (funMap pspTarget Fin.elim0)

theorem isPositivePSP_iff (M : Type*) [pspLanguage.Structure M] :
    IsPositivePSP M ↔ UpwardClosure M (funMap pspTarget Fin.elim0) := Iff.rfl

/-- A Boolean query over finite `pspLanguage`-structures is expressible in `LREC_=` if some
`LREC_=` sentence holds on exactly the positive finite instances (at universe `Type`). -/
@[expose] def ExpressibleInLrec (P : ∀ (M : Type) [Finite M] [pspLanguage.Structure M], Prop) :
    Prop :=
  ∃ φ : LrecSentence pspLanguage,
    ∀ (M : Type) [Finite M] [pspLanguage.Structure M], φ.SentenceRealize M ↔ P M

/-! ### `PSP` is definable in `Cslib.Logic.FO.LFP` (`preliminaries.tex:180-181`) -/

private def pspLfpBodyRaw :
    Cslib.Logic.FO.LFP.RawFormula pspLanguage [1] (Empty ⊕ Fin 1) :=
  .disj
    (.ofFO (pspSource.formula ![Term.var (Sum.inr 0)]))
    (.ex (.ex
      (.conj (.rel .here ![Term.var (some none)])
        (.conj (.rel .here ![Term.var none])
          (.ofFO (pspRel.formula ![Term.var (some none), Term.var none,
            Term.var (some (some (Sum.inr 0)))]))))))

private theorem pspLfpBodyRaw_wellFormed :
    pspLfpBodyRaw.wellFormed Cslib.Logic.FO.LFP.policy = true := by
  decide

private theorem pspLfpBodyRaw_positive : Cslib.Logic.FO.LFP.Positive pspLfpBodyRaw := by
  decide

/-- The checked `FO(LFP)` sentence
`[lfp_{X, u} S(u) ∨ (∃ v w, X(v) ∧ X(w) ∧ R(v, w, u))](t)` defining `PSP`
(`preliminaries.tex:181`), using `Cslib.Logic.FO.LFP.Formula`. -/
def pspLfpSentence : Cslib.Logic.FO.LFP.Formula pspLanguage [] Empty :=
  Cslib.Logic.FO.LFP.Formula.lfp
    ⟨pspLfpBodyRaw, pspLfpBodyRaw_wellFormed⟩
    pspLfpBodyRaw_positive
    ![Term.func pspTarget Fin.elim0]

/-- `PSP` is definable in `FO(LFP)` (`preliminaries.tex:180-181`): the checked `Cslib.Logic.FO.LFP`
sentence `pspLfpSentence` holds on a `pspLanguage`-structure `M` iff `IsPositivePSP M`. -/
theorem pspLfpSentence_realize_iff (M : Type*) [pspLanguage.Structure M] :
    pspLfpSentence.Realize (M := M) Cslib.Logic.FO.Operator.RelEnv.empty Empty.elim ↔
      IsPositivePSP M := by
  rw [pspLfpSentence, Cslib.Logic.FO.LFP.Formula.realize_lfp]
  have harg : (fun i : Fin 1 => ((![Term.func pspTarget Fin.elim0] :
      Fin 1 → pspLanguage.Term Empty) i).realize (M := M) Empty.elim) =
      ![@funMap pspLanguage M _ 0 pspTarget Fin.elim0] := by
    funext i
    rw [Subsingleton.elim i 0]
    change funMap pspTarget (fun j => Term.realize Empty.elim (Fin.elim0 j)) =
      funMap pspTarget Fin.elim0
    congr 1
    funext j
    exact Fin.elim0 j
  rw [harg]
  have hstep_iff : ∀ (R : Set (Fin 1 → M)) (u : M),
      ![u] ∈ Cslib.Logic.FO.LFP.step pspLfpBodyRaw Cslib.Logic.FO.Operator.RelEnv.empty
        Empty.elim R ↔
      RelMap pspSource ![u] ∨
        ∃ v w : M, ![v] ∈ R ∧ ![w] ∈ R ∧ RelMap pspRel ![v, w, u] := by
    intro R u
    simp only [Cslib.Logic.FO.LFP.step, Set.mem_ofPred_eq, pspLfpBodyRaw,
      Cslib.Logic.FO.Operator.Formula.realize_disj,
      Cslib.Logic.FO.Operator.Formula.realize_ofFO,
      Cslib.Logic.FO.Operator.Formula.realize_ex,
      Cslib.Logic.FO.Operator.Formula.realize_conj,
      Cslib.Logic.FO.Operator.Formula.realize_rel,
      Cslib.Logic.FO.Operator.RelEnv.cons,
      Relations.formula, Formula.Realize, BoundedFormula.realize_rel]
    refine or_congr ?_ (exists_congr fun v => exists_congr fun w => ?_)
    · refine iff_of_eq (congrArg (RelMap pspSource) (funext fun i => ?_))
      rw [Subsingleton.elim i 0]; rfl
    · refine and_congr ?_ (and_congr ?_ ?_)
      · refine iff_of_eq (congrArg (· ∈ R) (funext fun i => ?_))
        rw [Subsingleton.elim i 0]; rfl
      · refine iff_of_eq (congrArg (· ∈ R) (funext fun i => ?_))
        rw [Subsingleton.elim i 0]; rfl
      · refine iff_of_eq (congrArg (RelMap pspRel) (funext fun i => ?_))
        fin_cases i <;> rfl
  constructor
  · intro hlfp
    have hpre : Cslib.Logic.FO.LFP.step pspLfpBodyRaw Cslib.Logic.FO.Operator.RelEnv.empty
        Empty.elim {xs : Fin 1 → M | UpwardClosure M (xs 0)} ⊆
        {xs : Fin 1 → M | UpwardClosure M (xs 0)} := by
      intro xs hxs
      have hxs_eq : xs = ![xs 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      rw [hxs_eq] at hxs
      rcases (hstep_iff _ (xs 0)).mp hxs with hbase | ⟨v, w, hv, hw, hrel⟩
      · exact UpwardClosure.base hbase
      · exact UpwardClosure.step hv hw hrel
    have hmem := Cslib.Logic.FO.LFP.lfp_le pspLfpBodyRaw pspLfpBodyRaw_positive
      Cslib.Logic.FO.Operator.RelEnv.empty Empty.elim hpre hlfp
    exact hmem
  · intro hup
    have hfp := Cslib.Logic.FO.LFP.step_lfp (M := M) pspLfpBodyRaw pspLfpBodyRaw_positive
      Cslib.Logic.FO.Operator.RelEnv.empty Empty.elim
    have hmem_of_up : ∀ u : M, UpwardClosure M u →
        ![u] ∈ (Cslib.Logic.FO.LFP.stepHom pspLfpBodyRaw pspLfpBodyRaw_positive
          Cslib.Logic.FO.Operator.RelEnv.empty Empty.elim).lfp := by
      intro u hu
      induction hu with
      | base hs =>
        rw [← hfp]
        exact (hstep_iff _ _).mpr (Or.inl hs)
      | step _ _ hr iha ihb =>
        rw [← hfp]
        exact (hstep_iff _ _).mpr (Or.inr ⟨_, _, iha, ihb, hr⟩)
    exact hmem_of_up _ hup

end Papers.arxiv_2107_05296
