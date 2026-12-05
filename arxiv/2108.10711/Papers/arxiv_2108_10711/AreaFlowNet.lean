module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Nöllenburg, Anaïs Villedieu, Jules
   Wulms, "Layered Area-Proportional Rectangle Contact Representations", arXiv:2108.10711,
   https://arxiv.org/abs/2108.10711. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10711.Defs
public import TauCeti.Combinatorics.Network.Basic
public import TauCeti.Combinatorics.Network.Excess
public import TauCeti.Combinatorics.Network.Flow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Area-Minimization Flow Network and Flow-to-Representation Reconstruction

Construction of the minimum-cost flow network `N = (G', l, c, b, cost)` from Section 2
(`main.tex:141–179`) and Appendix A (`main.tex:265–286`) of
*Layered Area-Proportional Rectangle Contact Representations* (`arXiv:2108.10711`), built on top of
`TauCeti.Combinatorics.Network` (`TauCeti.Network`, `TauCeti.BoundedFlow`).

## Main definitions

* `Papers.arxiv_2108_10711.FlowNode`: vertices `s`, `t`, slot inputs (`l_i`, `v^a_{i,j}`,
  `g_{i,j}`, `r_i`), and rectangle outputs (`v^b_{i,j}`).
* `Papers.arxiv_2108_10711.areaNetwork`: the `TauCeti.Network ℝ (FlowNode G)` with lower bounds
  `areaLower G` and upper bounds `areaUpper G B`.
* `Papers.arxiv_2108_10711.FeasibleAreaFlow`: feasible flow of total value `B` in
  `areaNetwork G B`, with total gap-vertex cost `FeasibleAreaFlow.cost`.
* `Papers.arxiv_2108_10711.reprOfFlow`: row-by-row left-aligned reconstruction of a
  representation from a feasible flow (`main.tex:171`).

## Main results

* `Papers.arxiv_2108_10711.uncapacitated_flow_le_supply`: capping uncapacitated arcs at
  `max B 0` is lossless for nonnegative conserved flows of value `B`.
* `Papers.arxiv_2108_10711.reprOfFlow_isValid`: every feasible flow yields a valid
  representation.
* `Papers.arxiv_2108_10711.totalGapLength_reprOfFlow`: the total gap length of `reprOfFlow f`
  equals `f.cost`.
* `Papers.arxiv_2108_10711.reprOfFlow_fitsInBox`: `reprOfFlow f` fits inside `[0, B]`.
* `Papers.arxiv_2108_10711.reprOfFlow_prefix_slot_count`: `O(|V|)` prefix-sum slot count.
-/

public section

namespace Papers.arxiv_2108_10711

open Finset

/-! ### Flow network vertices, arcs, bounds, and costs -/

/-- Vertices of the area-minimization flow network `N = (G', l, c, b, cost)` (`main.tex:268`).
On layer `i` with `n_i` rectangles, slot index `a : Fin (2 * n_i + 1)` encodes:
* `a = 0`: left buffer `l_i`;
* `a = 2 * j + 1`: rectangle input vertex `v^a_{i,j}`;
* `a = 2 * j + 2` (`j < n_i - 1`): gap vertex `g_{i,j}`;
* `a = 2 * n_i`: right buffer `r_i`.
`rectOut i j` is the rectangle output vertex `v^b_{i,j}`. -/
inductive FlowNode (G : LayeredGraph) : Type
  /-- Global source `s`. -/
  | source
  /-- Global sink `t`. -/
  | sink
  /-- Input slot node (`l_i`, `v^a_{i,j}`, `g_{i,j}`, or `r_i`) on layer `i`. -/
  | slotIn (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1))
  /-- Rectangle output node `v^b_{i,j}` on layer `i`. -/
  | rectOut (i : Fin G.numLayers) (j : Fin (G.layerSize i))

/-- Equivalence establishing `Fintype` and `DecidableEq` on `FlowNode G`. -/
def flowNodeEquiv (G : LayeredGraph) :
    FlowNode G ≃
      (Unit ⊕ Unit ⊕ (Σ i : Fin G.numLayers, Fin (2 * G.layerSize i + 1)) ⊕ G.Vertex) where
  toFun
    | .source => Sum.inl ()
    | .sink => Sum.inr (Sum.inl ())
    | .slotIn i a => Sum.inr (Sum.inr (Sum.inl ⟨i, a⟩))
    | .rectOut i j => Sum.inr (Sum.inr (Sum.inr ⟨i, j⟩))
  invFun
    | Sum.inl () => .source
    | Sum.inr (Sum.inl ()) => .sink
    | Sum.inr (Sum.inr (Sum.inl ⟨i, a⟩)) => .slotIn i a
    | Sum.inr (Sum.inr (Sum.inr ⟨i, j⟩)) => .rectOut i j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | ⟨i, a⟩ | ⟨i, j⟩ <;> rfl

instance instDecidableEqFlowNode (G : LayeredGraph) : DecidableEq (FlowNode G) :=
  (flowNodeEquiv G).decidableEq

instance instFintypeFlowNode (G : LayeredGraph) : Fintype (FlowNode G) :=
  Fintype.ofEquiv _ (flowNodeEquiv G).symm

/-- The output node associated with slot `a` on layer `i`: `rectOut i j` if `a = 2 * j + 1`, and
`slotIn i a` otherwise (for buffers and gaps). -/
@[expose] def slotOutNode (G : LayeredGraph) (i : Fin G.numLayers)
    (a : Fin (2 * G.layerSize i + 1)) : FlowNode G :=
  if h : a.1 % 2 = 1 then
    .rectOut i ⟨a.1 / 2, by omega⟩
  else
    .slotIn i a

theorem slotOutNode_of_odd (G : LayeredGraph) (i : Fin G.numLayers)
    (a : Fin (2 * G.layerSize i + 1)) (hodd : a.1 % 2 = 1) :
    slotOutNode G i a = .rectOut i ⟨a.1 / 2, by omega⟩ := by
  dsimp [slotOutNode]; simp only [hodd, ↓reduceDIte]

theorem slotOutNode_of_even (G : LayeredGraph) (i : Fin G.numLayers)
    (a : Fin (2 * G.layerSize i + 1)) (heven : a.1 % 2 ≠ 1) :
    slotOutNode G i a = .slotIn i a := by
  dsimp [slotOutNode]; simp only [heven, ↓reduceDIte]

theorem slotOutNode_rect (G : LayeredGraph) (i : Fin G.numLayers) (j : Fin (G.layerSize i)) :
    slotOutNode G i ⟨2 * j.1 + 1, by omega⟩ = .rectOut i j := by
  rw [slotOutNode_of_odd _ _ _ (by dsimp; omega)]
  exact congrArg (FlowNode.rectOut i) (Fin.ext (by dsimp; omega))

/-- `slotOutNode G i` is injective on slots of layer `i`. -/
theorem slotOutNode_injective (G : LayeredGraph) (i : Fin G.numLayers) :
    Function.Injective (slotOutNode G i) := by
  intro a₁ a₂ heq
  dsimp [slotOutNode] at heq
  by_cases h1 : a₁.1 % 2 = 1 <;> by_cases h2 : a₂.1 % 2 = 1 <;>
    simp only [h1, h2, ↓reduceDIte] at heq
  · injection heq with _ hfin
    have hval := congrArg Fin.val hfin
    exact Fin.ext (by dsimp at hval; omega)
  · cases heq
  · cases heq
  · injection heq

/-- Whether slot `a` on layer `i` is an interior gap vertex `g_{i,j}` (cost `1` on incoming arcs).
-/
@[expose] def isGapSlot (G : LayeredGraph) (i : Fin G.numLayers)
    (a : Fin (2 * G.layerSize i + 1)) : Prop :=
  a.1 % 2 = 0 ∧ 0 < a.1 ∧ a.1 < 2 * G.layerSize i

instance instDecidableIsGapSlot (G : LayeredGraph) (i : Fin G.numLayers)
    (a : Fin (2 * G.layerSize i + 1)) : Decidable (isGapSlot G i a) :=
  inferInstanceAs (Decidable (a.1 % 2 = 0 ∧ 0 < a.1 ∧ a.1 < 2 * G.layerSize i))

/-- Leftmost allowed target slot index on layer `i + 1` for slot `a` on layer `i`
(`main.tex:275–281`). -/
@[expose] def slotLoAt (G : LayeredGraph) (i : Fin G.numLayers) (hi : i.1 + 1 < G.numLayers)
    (a : Fin (2 * G.layerSize i + 1)) : ℕ :=
  if ha : a.1 = 0 then 0
  else 2 * ((G.strip ⟨i.1, by omega⟩).lo
    ⟨(a.1 - 1) / 2, by change (a.1 - 1) / 2 < G.layerSize i; omega⟩).1

theorem slotLoAt_zero (G : LayeredGraph) (i : Fin G.numLayers) (hi : i.1 + 1 < G.numLayers)
    (a : Fin (2 * G.layerSize i + 1)) (ha : a.1 = 0) :
    slotLoAt G i hi a = 0 := by
  dsimp [slotLoAt]; simp only [ha, ↓reduceDIte]

theorem slotLoAt_pos (G : LayeredGraph) (s : Fin (G.numLayers - 1))
    (a : Fin (2 * G.layerSize (G.stripBot s) + 1)) (ha : a.1 ≠ 0) :
    slotLoAt G (G.stripBot s) (by rw [LayeredGraph.stripBot_val]; omega) a =
      2 * ((G.strip s).lo
        ⟨(a.1 - 1) / 2, by change (a.1 - 1) / 2 < G.layerSize (G.stripBot s); omega⟩).1 := by
  dsimp [slotLoAt]; simp only [ha, ↓reduceDIte]

/-- Rightmost allowed target slot index on layer `i + 1` for slot `a` on layer `i`
(`main.tex:275–281`). -/
@[expose] def slotHiAt (G : LayeredGraph) (i : Fin G.numLayers) (hi : i.1 + 1 < G.numLayers)
    (a : Fin (2 * G.layerSize i + 1)) : ℕ :=
  if ha : a.1 = 2 * G.layerSize i then 2 * G.layerSize ⟨i.1 + 1, hi⟩
  else 2 * ((G.strip ⟨i.1, by omega⟩).hi
    ⟨a.1 / 2, by change a.1 / 2 < G.layerSize i; omega⟩).1 + 2

theorem slotHiAt_last (G : LayeredGraph) (s : Fin (G.numLayers - 1))
    (a : Fin (2 * G.layerSize (G.stripBot s) + 1)) (ha : a.1 = 2 * G.layerSize (G.stripBot s)) :
    slotHiAt G (G.stripBot s) (by rw [LayeredGraph.stripBot_val]; omega) a =
      2 * G.layerSize (G.stripTop s) := by
  dsimp [slotHiAt]; simp only [ha, ↓reduceDIte]

theorem slotHiAt_ne_last (G : LayeredGraph) (s : Fin (G.numLayers - 1))
    (a : Fin (2 * G.layerSize (G.stripBot s) + 1)) (ha : a.1 ≠ 2 * G.layerSize (G.stripBot s)) :
    slotHiAt G (G.stripBot s) (by rw [LayeredGraph.stripBot_val]; omega) a =
      2 * ((G.strip s).hi
        ⟨a.1 / 2, by change a.1 / 2 < G.layerSize (G.stripBot s); omega⟩).1 + 2 := by
  dsimp [slotHiAt]; simp only [ha, ↓reduceDIte]

/-- Directed adjacency predicate of the area-minimization flow network (`main.tex:268–281`). -/
@[expose] def HasAreaArc (G : LayeredGraph) : FlowNode G → FlowNode G → Prop
  | .source, .slotIn i _ => i.1 = 0
  | .slotIn i a, .rectOut i' j => i = i' ∧ a.1 = 2 * j.1 + 1
  | .slotIn i a, .slotIn i' b =>
      a.1 % 2 = 0 ∧
      ∃ h : i.1 + 1 = i'.1,
        slotLoAt G i (by omega) a ≤ b.1 ∧ b.1 ≤ slotHiAt G i (by omega) a
  | .rectOut i j, .slotIn i' b =>
      ∃ h : i.1 + 1 = i'.1,
        2 * ((G.strip ⟨i.1, by omega⟩).lo
          ⟨j.1, by change j.1 < G.layerSize i; exact j.2⟩).1 ≤ b.1 ∧
        b.1 ≤ 2 * ((G.strip ⟨i.1, by omega⟩).hi
          ⟨j.1, by change j.1 < G.layerSize i; exact j.2⟩).1 + 2
  | .slotIn i a, .sink => a.1 % 2 = 0 ∧ i.1 + 1 = G.numLayers
  | .rectOut i _, .sink => i.1 + 1 = G.numLayers
  | _, _ => False

instance instDecidableHasAreaArc (G : LayeredGraph) (u v : FlowNode G) :
    Decidable (HasAreaArc G u v) := by
  cases u <;> cases v <;> dsimp [HasAreaArc] <;> infer_instance

/-- Arrow family `AreaArc G u v` for `TauCeti.Network`: at most one arrow between `u` and `v`. -/
abbrev AreaArc (G : LayeredGraph) (u v : FlowNode G) : Type :=
  PLift (HasAreaArc G u v)

instance instFintypeAreaArc (G : LayeredGraph) (u v : FlowNode G) :
    Fintype (AreaArc G u v) :=
  if h : HasAreaArc G u v then
    ⟨{⟨h⟩}, fun ⟨h'⟩ ↦ by simp⟩
  else
    ⟨∅, fun ⟨h'⟩ ↦ absurd h' h⟩

/-- Lower capacity bound `l(e)`: `w_{i,j}` on internal edges `(v^a_{i,j}, v^b_{i,j})`, `0`
elsewhere (`main.tex:271–273`). -/
@[expose] def areaLower (G : LayeredGraph) : TauCeti.Assignment (AreaArc G) ℝ :=
  fun u v _ ↦ match u, v with
    | .slotIn _ _, .rectOut i j => G.width i j
    | _, _ => 0

/-- Upper capacity bound `c(e)`: `w_{i,j}` on internal edges `(v^a_{i,j}, v^b_{i,j})`, and
`max B 0` on all other arcs (lossless for nonnegative flows of total value `B` on this DAG;
see `uncapacitated_flow_le_supply`). -/
@[expose] def areaUpper (G : LayeredGraph) (B : ℝ) : TauCeti.Assignment (AreaArc G) ℝ :=
  fun u v _ ↦ match u, v with
    | .slotIn _ _, .rectOut i j => G.width i j
    | _, _ => max B 0

/-- The area-minimization network as a `TauCeti.Network ℝ (FlowNode G)`. -/
def areaNetwork (G : LayeredGraph) (B : ℝ) : TauCeti.Network ℝ (FlowNode G) where
  Hom := AreaArc G
  lower := areaLower G
  upper := areaUpper G B
  lower_le_upper {u v} _ := by
    cases u <;> cases v <;> dsimp [areaLower, areaUpper] <;>
      first | exact le_rfl | exact le_max_right B 0

/-- Edge cost assignment (`main.tex:143, 279, 281`): `1` for every arc entering an interior gap
vertex `g_{i,j}`, and `0` otherwise. -/
@[expose] def areaCost (G : LayeredGraph) : TauCeti.Assignment (AreaArc G) ℝ :=
  fun _ v _ ↦ match v with
    | .slotIn i a => if isGapSlot G i a then 1 else 0
    | _ => 0

/-- A feasible flow of total supply `B` in `areaNetwork G B` (`main.tex:142–147, 269`). -/
@[ext]
structure FeasibleAreaFlow (G : LayeredGraph) (B : ℝ) where
  /-- Underlying `TauCeti.BoundedFlow` between `areaLower G` and `areaUpper G B`. -/
  flow : TauCeti.BoundedFlow (areaLower G) (areaUpper G B) FlowNode.source FlowNode.sink
  /-- Net sink demand equals `B` (and source supply equals `B`). -/
  val_eq : flow.val = B

/-- Total cost `∑_{e ∈ E'} cost(e) · f(e)` of a feasible flow (`main.tex:142–143`). -/
def FeasibleAreaFlow.cost {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B) : ℝ :=
  ∑ u : FlowNode G, ∑ v : FlowNode G, ∑ e : AreaArc G u v, areaCost G e * f.flow.toFun e

/-- A feasible flow `f` is a *minimum-cost flow* in `areaNetwork G B` if no feasible flow in
`areaNetwork G B` has strictly smaller cost (`main.tex:158`). -/
def IsMinCostAreaFlow {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B) : Prop :=
  ∀ f' : FeasibleAreaFlow G B, f.cost ≤ f'.cost

theorem isMinCostAreaFlow_iff {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B) :
    IsMinCostAreaFlow f ↔ ∀ f' : FeasibleAreaFlow G B, f.cost ≤ f'.cost := by rfl

/-! ### Slot-flow extraction and algebraic properties -/

/-- Value of an assignment on the unique arc from `u` to `v` (or `0` if none exists). -/
@[expose] def arcVal {G : LayeredGraph} (f : TauCeti.Assignment (AreaArc G) ℝ)
    (u v : FlowNode G) : ℝ :=
  ∑ e : AreaArc G u v, f e

theorem arcVal_eq_zero {G : LayeredGraph} (f : TauCeti.Assignment (AreaArc G) ℝ)
    {u v : FlowNode G} (h : ¬ HasAreaArc G u v) : arcVal f u v = 0 := by
  dsimp [arcVal]
  exact Finset.sum_eq_zero fun ⟨he⟩ _ ↦ absurd he h

theorem arcVal_of_arc {G : LayeredGraph} (f : TauCeti.Assignment (AreaArc G) ℝ)
    {u v : FlowNode G} (h : HasAreaArc G u v) : arcVal f u v = f ⟨h⟩ := by
  dsimp [arcVal]
  refine Finset.sum_eq_single (⟨h⟩ : AreaArc G u v)
    (fun e _ hne ↦ absurd (by cases e; rfl) hne) (fun hm ↦ absurd (mem_univ _) hm)

theorem arcVal_nonneg {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B)
    (u v : FlowNode G) : 0 ≤ arcVal f.flow.toFun u v := by
  dsimp [arcVal]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  have hlo := f.flow.lower_le e
  cases u <;> cases v <;> dsimp [areaLower] at hlo
  all_goals first | exact hlo | exact le_trans (le_of_lt (G.width_pos _ _)) hlo

theorem hasAreaArc_slotOutNode_slotIn_iff (G : LayeredGraph)
    (s : Fin (G.numLayers - 1))
    (a : Fin (2 * G.layerSize (G.stripBot s) + 1))
    (b : Fin (2 * G.layerSize (G.stripTop s) + 1)) :
    HasAreaArc G (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b) ↔
      slotLoAt G (G.stripBot s) (by rw [LayeredGraph.stripBot_val]; omega) a ≤ b.1 ∧
      b.1 ≤ slotHiAt G (G.stripBot s) (by rw [LayeredGraph.stripBot_val]; omega) a := by
  dsimp [slotOutNode]
  split_ifs with hodd
  · dsimp [HasAreaArc, slotLoAt, slotHiAt]
    have ha0 : a.1 ≠ 0 := by omega
    have haLast : a.1 ≠ 2 * G.layerSize (G.stripBot s) := by omega
    simp only [ha0, haLast, ↓reduceDIte]
    have hdiv : (a.1 - 1) / 2 = a.1 / 2 := by omega
    constructor
    · rintro ⟨_, h1, h2⟩
      refine ⟨?_, ?_⟩
      · convert h1 using 4; exact Fin.ext hdiv
      · exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨trivial, ?_, h2⟩
      convert h1 using 4; exact Fin.ext hdiv.symm
  · dsimp [HasAreaArc]
    have hev : a.1 % 2 = 0 := by omega
    constructor
    · rintro ⟨_, _, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨hev, rfl, h1, h2⟩

/-- Total flow entering slot `a` on layer `i`. -/
@[expose] def slotInFlow {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B)
    (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1)) : ℝ :=
  ∑ u : FlowNode G, arcVal f.flow.toFun u (.slotIn i a)

theorem slotInFlow_nonneg {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B)
    (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1)) :
    0 ≤ slotInFlow f i a :=
  Finset.sum_nonneg fun u _ ↦ arcVal_nonneg f u _

/-- General strip-level inflow sum identity for any assignment `f`. -/
theorem sum_arcVal_in_strip {G : LayeredGraph} (f : TauCeti.Assignment (AreaArc G) ℝ)
    (s : Fin (G.numLayers - 1)) (b : Fin (2 * G.layerSize (G.stripTop s) + 1)) :
    ∑ u : FlowNode G, arcVal f u (.slotIn (G.stripTop s) b) =
      ∑ a : Fin (2 * G.layerSize (G.stripBot s) + 1),
        arcVal f (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b) := by
  let emb : Fin (2 * G.layerSize (G.stripBot s) + 1) ↪ FlowNode G :=
    ⟨slotOutNode G (G.stripBot s), slotOutNode_injective G (G.stripBot s)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]; rfl
  · intro u _ hu
    apply arcVal_eq_zero
    cases u with
    | source => dsimp [HasAreaArc]; omega
    | sink => simp [HasAreaArc]
    | slotIn i a =>
      dsimp [HasAreaArc]
      rintro ⟨hev, hi, _, _⟩
      have heq : i = G.stripBot s := Fin.ext (by rw [LayeredGraph.stripBot_val]; omega)
      subst heq
      apply hu
      refine Finset.mem_map.2 ⟨a, Finset.mem_univ a, ?_⟩
      dsimp [emb, slotOutNode]
      have hne : a.1 % 2 ≠ 1 := by omega
      simp [hne]
    | rectOut i j =>
      dsimp [HasAreaArc]
      rintro ⟨hi, _, _⟩
      have heq : i = G.stripBot s := Fin.ext (by rw [LayeredGraph.stripBot_val]; omega)
      subst heq
      apply hu
      refine Finset.mem_map.2 ⟨⟨2 * j.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp [emb, slotOutNode]
      have hodd : (2 * j.1 + 1) % 2 = 1 := by omega
      simp only [hodd, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)

/-- General strip-level outflow sum identity for any assignment `f`. -/
theorem sum_arcVal_out_strip {G : LayeredGraph} (f : TauCeti.Assignment (AreaArc G) ℝ)
    (s : Fin (G.numLayers - 1)) (a : Fin (2 * G.layerSize (G.stripBot s) + 1)) :
    ∑ w : FlowNode G, arcVal f (slotOutNode G (G.stripBot s) a) w =
      ∑ b : Fin (2 * G.layerSize (G.stripTop s) + 1),
        arcVal f (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b) := by
  let emb : Fin (2 * G.layerSize (G.stripTop s) + 1) ↪ FlowNode G :=
    ⟨fun b ↦ .slotIn (G.stripTop s) b, fun _ _ h ↦ by cases h; rfl⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]; rfl
  · intro w _ hw
    apply arcVal_eq_zero
    dsimp [slotOutNode]
    split_ifs with hodd
    · cases w with
      | source | rectOut _ _ => simp [HasAreaArc]
      | sink => dsimp [HasAreaArc]; rw [LayeredGraph.stripBot_val]; omega
      | slotIn i' b =>
        dsimp [HasAreaArc]
        rintro ⟨hi', _, _⟩
        rw [LayeredGraph.stripBot_val] at hi'
        have heq : i' = G.stripTop s := Fin.ext (by rw [LayeredGraph.stripTop_val]; omega)
        subst heq
        exact hw (Finset.mem_map.2 ⟨b, Finset.mem_univ b, rfl⟩)
    · cases w with
      | source => simp [HasAreaArc]
      | sink => dsimp [HasAreaArc]; rw [LayeredGraph.stripBot_val]; omega
      | rectOut _ _ => dsimp [HasAreaArc]; rintro ⟨_, ha_eq⟩; omega
      | slotIn i' b =>
        dsimp [HasAreaArc]
        rintro ⟨_, hi', _, _⟩
        rw [LayeredGraph.stripBot_val] at hi'
        have heq : i' = G.stripTop s := Fin.ext (by rw [LayeredGraph.stripTop_val]; omega)
        subst heq
        exact hw (Finset.mem_map.2 ⟨b, Finset.mem_univ b, rfl⟩)

theorem hasAreaArc_slotOutNode_sink (G : LayeredGraph) (i : Fin G.numLayers)
    (hlast : i.1 + 1 = G.numLayers) (a : Fin (2 * G.layerSize i + 1)) :
    HasAreaArc G (slotOutNode G i a) .sink := by
  dsimp [slotOutNode]
  split_ifs with hodd
  · exact hlast
  · exact ⟨by omega, hlast⟩

theorem sum_arcVal_in_layer0 {G : LayeredGraph} (f : TauCeti.Assignment (AreaArc G) ℝ)
    (a : Fin (2 * G.layerSize ⟨0, G.numLayers_pos⟩ + 1)) :
    ∑ u : FlowNode G, arcVal f u (.slotIn ⟨0, G.numLayers_pos⟩ a) =
      arcVal f .source (.slotIn ⟨0, G.numLayers_pos⟩ a) := by
  refine Finset.sum_eq_single FlowNode.source ?_ (fun hm ↦ absurd (mem_univ _) hm)
  intro u _ hne; apply arcVal_eq_zero
  cases u with
  | source => exact absurd rfl hne
  | sink => simp [HasAreaArc]
  | slotIn _ _ => dsimp [HasAreaArc]; rintro ⟨_, h, _⟩; omega
  | rectOut _ _ => dsimp [HasAreaArc]; rintro ⟨h, _⟩; omega

theorem sum_arcVal_out_lastLayer {G : LayeredGraph} (f : TauCeti.Assignment (AreaArc G) ℝ)
    (i : Fin G.numLayers) (hlast : i.1 + 1 = G.numLayers)
    (a : Fin (2 * G.layerSize i + 1)) :
    ∑ w : FlowNode G, arcVal f (slotOutNode G i a) w =
      arcVal f (slotOutNode G i a) .sink := by
  refine Finset.sum_eq_single FlowNode.sink ?_ (fun hm ↦ absurd (mem_univ _) hm)
  intro w _ hne; apply arcVal_eq_zero
  dsimp [slotOutNode]; split_ifs with hodd
  · cases w with
    | source | rectOut _ _ => simp [HasAreaArc]
    | sink => exact absurd rfl hne
    | slotIn _ _ => dsimp [HasAreaArc]; rintro ⟨h, _⟩; omega
  · cases w with
    | source => simp [HasAreaArc]
    | sink => exact absurd rfl hne
    | rectOut _ _ => dsimp [HasAreaArc]; rintro ⟨_, ha_eq⟩; omega
    | slotIn _ _ => dsimp [HasAreaArc]; rintro ⟨_, h, _⟩; omega

theorem sum_arcVal_out_rectIn {G : LayeredGraph} (f : TauCeti.Assignment (AreaArc G) ℝ)
    (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1)) (hodd : a.1 % 2 = 1) :
    ∑ w : FlowNode G, arcVal f (.slotIn i a) w =
      arcVal f (.slotIn i a) (.rectOut i ⟨a.1 / 2, by omega⟩) := by
  refine Finset.sum_eq_single (FlowNode.rectOut i ⟨a.1 / 2, by omega⟩) ?_
    (fun hm ↦ absurd (mem_univ _) hm)
  intro w _ hne; apply arcVal_eq_zero
  cases w with
  | source => simp [HasAreaArc]
  | sink | slotIn _ _ => simp [HasAreaArc, hodd]
  | rectOut i' j' =>
    dsimp [HasAreaArc]; rintro ⟨rfl, ha_eq⟩
    exact hne (by congr 1; exact Fin.ext (by dsimp; omega))

theorem sum_arcVal_in_rectOut {G : LayeredGraph} (f : TauCeti.Assignment (AreaArc G) ℝ)
    (i : Fin G.numLayers) (j : Fin (G.layerSize i)) :
    ∑ u : FlowNode G, arcVal f u (.rectOut i j) =
      arcVal f (.slotIn i ⟨2 * j.1 + 1, by omega⟩) (.rectOut i j) := by
  refine Finset.sum_eq_single (FlowNode.slotIn i ⟨2 * j.1 + 1, by omega⟩) ?_
    (fun hm ↦ absurd (mem_univ _) hm)
  intro u _ hne; apply arcVal_eq_zero
  cases u with
  | source | sink | rectOut _ _ => simp [HasAreaArc]
  | slotIn i' a' =>
    dsimp [HasAreaArc]; rintro ⟨rfl, ha'_eq⟩
    exact hne (by congr 1; exact Fin.ext (by dsimp; omega))

theorem sum_arcVal_out_sink {G : LayeredGraph} (f : TauCeti.Assignment (AreaArc G) ℝ) :
    ∑ w : FlowNode G, arcVal f .sink w = 0 :=
  Finset.sum_eq_zero fun w _ ↦ arcVal_eq_zero _ (by cases w <;> simp [HasAreaArc])

theorem sum_arcVal_in_sink {G : LayeredGraph} (f : TauCeti.Assignment (AreaArc G) ℝ) :
    ∑ u : FlowNode G, arcVal f u .sink =
      ∑ a : Fin (2 * G.layerSize ⟨G.numLayers - 1, Nat.sub_lt G.numLayers_pos Nat.one_pos⟩ + 1),
        arcVal f (slotOutNode G ⟨G.numLayers - 1, Nat.sub_lt G.numLayers_pos Nat.one_pos⟩ a)
          .sink := by
  let iLast : Fin G.numLayers := ⟨G.numLayers - 1, Nat.sub_lt G.numLayers_pos Nat.one_pos⟩
  let emb : Fin (2 * G.layerSize iLast + 1) ↪ FlowNode G :=
    ⟨slotOutNode G iLast, slotOutNode_injective G iLast⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]; rfl
  · intro u _ hu; apply arcVal_eq_zero
    cases u with
    | source | sink => simp [HasAreaArc]
    | slotIn i a =>
      dsimp [HasAreaArc]; rintro ⟨hev, hi⟩
      have : i = iLast := Fin.ext (by dsimp [iLast]; omega)
      subst this; apply hu
      refine Finset.mem_map.2 ⟨a, Finset.mem_univ a, ?_⟩
      exact slotOutNode_of_even G iLast a (by omega)
    | rectOut i j =>
      dsimp [HasAreaArc]; intro hi
      have : i = iLast := Fin.ext (by dsimp [iLast]; omega)
      subst this; apply hu
      refine Finset.mem_map.2 ⟨⟨2 * j.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
      exact slotOutNode_rect G iLast j

theorem areaLower_le_of_bounds {G : LayeredGraph} (f : TauCeti.Assignment (AreaArc G) ℝ)
    (hrect : ∀ (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1)) (j : Fin (G.layerSize i))
      (e : AreaArc G (.slotIn i a) (.rectOut i j)), G.width i j ≤ f e)
    (hnonneg : ∀ {u v : FlowNode G} (e : AreaArc G u v), 0 ≤ f e) :
    ∀ {u v : FlowNode G} (e : AreaArc G u v), areaLower G e ≤ f e := by
  intro u v e
  cases u with
  | slotIn i a =>
    cases v with
    | rectOut i' j =>
      have hi : i = i' := e.down.1
      subst hi
      exact hrect i a j e
    | source | sink | slotIn _ _ => exact hnonneg e
  | source | sink | rectOut _ _ => exact hnonneg e

theorem areaUpper_ge_of_bounds {G : LayeredGraph} {B : ℝ} (f : TauCeti.Assignment (AreaArc G) ℝ)
    (hrect : ∀ (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1)) (j : Fin (G.layerSize i))
      (e : AreaArc G (.slotIn i a) (.rectOut i j)), f e ≤ G.width i j)
    (hleB : ∀ {u v : FlowNode G} (e : AreaArc G u v),
      (∀ i a i' j, ¬ (u = .slotIn i a ∧ v = .rectOut i' j)) → f e ≤ max B 0) :
    ∀ {u v : FlowNode G} (e : AreaArc G u v), f e ≤ areaUpper G B e := by
  intro u v e
  cases u with
  | slotIn i a =>
    cases v with
    | rectOut i' j =>
      have hi : i = i' := e.down.1
      subst hi
      exact hrect i a j e
    | source | sink | slotIn _ _ =>
      exact hleB e (fun _ _ _ _ h ↦ by cases h.2)
  | source | sink | rectOut _ _ =>
    exact hleB e (fun _ _ _ _ h ↦ by cases h.1)

/-- For any conserved assignment, flow entering `slotIn i a` equals flow leaving `slotOutNode i a`.
-/
private lemma sum_arcVal_in_eq_slotOut {G : LayeredGraph} (f : TauCeti.Assignment (AreaArc G) ℝ)
    (hcons : ∀ v : FlowNode G, v ≠ .source → v ≠ .sink → TauCeti.excessAt f v = 0)
    (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1)) :
    ∑ u : FlowNode G, arcVal f u (.slotIn i a) =
      ∑ w : FlowNode G, arcVal f (slotOutNode G i a) w := by
  have hc1 := hcons (.slotIn i a) (by simp) (by simp)
  rw [TauCeti.excessAt_def] at hc1
  have h1 : ∑ u : FlowNode G, arcVal f u (.slotIn i a) =
      ∑ w : FlowNode G, arcVal f (.slotIn i a) w := by
    dsimp [arcVal]; linarith
  dsimp [slotOutNode]
  split_ifs with hodd
  · let j : Fin (G.layerSize i) := ⟨a.1 / 2, by omega⟩
    have hout : ∑ w : FlowNode G, arcVal f (.slotIn i a) w =
        arcVal f (.slotIn i a) (.rectOut i j) := by
      refine Finset.sum_eq_single (FlowNode.rectOut i j) ?_ (fun hm ↦ absurd (mem_univ _) hm)
      intro w _ hne; apply arcVal_eq_zero
      cases w with
      | source => simp [HasAreaArc]
      | sink | slotIn _ _ => simp [HasAreaArc, hodd]
      | rectOut i' j' =>
        dsimp [HasAreaArc]; rintro ⟨rfl, ha_eq⟩
        exact hne (by congr 1; exact Fin.ext (by dsimp [j]; omega))
    have hc2 := hcons (.rectOut i j) (by simp) (by simp)
    rw [TauCeti.excessAt_def] at hc2
    have hin : ∑ u : FlowNode G, arcVal f u (.rectOut i j) =
        arcVal f (.slotIn i a) (.rectOut i j) := by
      refine Finset.sum_eq_single (FlowNode.slotIn i a) ?_ (fun hm ↦ absurd (mem_univ _) hm)
      intro u _ hne; apply arcVal_eq_zero
      cases u with
      | source | sink | rectOut _ _ => simp [HasAreaArc]
      | slotIn i' a' =>
        dsimp [HasAreaArc]; rintro ⟨rfl, ha'_eq⟩
        exact hne (by congr 1; exact Fin.ext (by dsimp [j] at ha'_eq; omega))
    dsimp [arcVal] at *
    linarith
  · exact h1

/-- Total flow entering every layer `i` equals `B` for any conserved assignment with sink demand
`B`. -/
private lemma sum_layer_in_eq_supply {G : LayeredGraph} {B : ℝ}
    (f : TauCeti.Assignment (AreaArc G) ℝ)
    (hcons : ∀ v : FlowNode G, v ≠ .source → v ≠ .sink → TauCeti.excessAt f v = 0)
    (hval : TauCeti.excessAt f .sink = B) (i : Fin G.numLayers) :
    ∑ a : Fin (2 * G.layerSize i + 1), ∑ u : FlowNode G, arcVal f u (.slotIn i a) = B := by
  obtain ⟨idx, hidx⟩ := i
  induction idx with
  | zero =>
    have hex_src : TauCeti.excessAt f .source = -B := by
      rw [← hval]
      exact TauCeti.excessAt_source_eq_neg_sink f hcons
    rw [TauCeti.excessAt_def] at hex_src
    have hin_src : ∑ u : FlowNode G, arcVal f u .source = 0 :=
      Finset.sum_eq_zero fun u _ ↦ arcVal_eq_zero f (by cases u <;> simp [HasAreaArc])
    have hout_src : ∑ w : FlowNode G, arcVal f .source w =
        ∑ a : Fin (2 * G.layerSize ⟨0, hidx⟩ + 1), arcVal f .source (.slotIn ⟨0, hidx⟩ a) := by
      let emb : Fin (2 * G.layerSize ⟨0, hidx⟩ + 1) ↪ FlowNode G :=
        ⟨fun a ↦ .slotIn ⟨0, hidx⟩ a, fun _ _ h ↦ by cases h; rfl⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]; rfl
      · intro w _ hw; apply arcVal_eq_zero
        cases w with
        | source | sink | rectOut _ _ => simp [HasAreaArc]
        | slotIn i' a =>
          dsimp [HasAreaArc]; intro hi'
          have : i' = ⟨0, hidx⟩ := Fin.ext hi'
          subst this; exact hw (Finset.mem_map.2 ⟨a, Finset.mem_univ a, rfl⟩)
    have hsrc_in : ∀ a : Fin (2 * G.layerSize ⟨0, hidx⟩ + 1),
        ∑ u : FlowNode G, arcVal f u (.slotIn ⟨0, hidx⟩ a) =
          arcVal f .source (.slotIn ⟨0, hidx⟩ a) := by
      intro a
      refine Finset.sum_eq_single FlowNode.source ?_ (fun hm ↦ absurd (mem_univ _) hm)
      intro u _ hne; apply arcVal_eq_zero
      cases u with
      | source => exact absurd rfl hne
      | sink => simp [HasAreaArc]
      | slotIn _ _ => dsimp [HasAreaArc]; rintro ⟨_, h, _⟩; omega
      | rectOut _ _ => dsimp [HasAreaArc]; rintro ⟨h, _⟩; omega
    simp_rw [hsrc_in]
    dsimp [arcVal] at *
    linarith
  | succ k ih =>
    let s : Fin (G.numLayers - 1) := ⟨k, by omega⟩
    have htop : G.stripTop s = ⟨k + 1, hidx⟩ := rfl
    have hbot : G.stripBot s = ⟨k, by omega⟩ := rfl
    rw [← htop]
    simp_rw [sum_arcVal_in_strip f s]
    rw [Finset.sum_comm]
    simp_rw [← sum_arcVal_out_strip f s, ← sum_arcVal_in_eq_slotOut f hcons (G.stripBot s)]
    exact ih (by omega)

theorem slotInFlow_rect {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B)
    (i : Fin G.numLayers) (j : Fin (G.layerSize i)) :
    slotInFlow f i ⟨2 * j.1 + 1, by omega⟩ = G.width i j := by
  have hcons := f.flow.conserve (.slotIn i ⟨2 * j.1 + 1, by omega⟩) (by simp) (by simp)
  rw [TauCeti.excessAt_def] at hcons
  have h1 : slotInFlow f i ⟨2 * j.1 + 1, by omega⟩ =
      ∑ w : FlowNode G, arcVal f.flow.toFun (.slotIn i ⟨2 * j.1 + 1, by omega⟩) w := by
    dsimp [slotInFlow, arcVal]; linarith
  have hout : ∑ w : FlowNode G, arcVal f.flow.toFun (.slotIn i ⟨2 * j.1 + 1, by omega⟩) w =
      arcVal f.flow.toFun (.slotIn i ⟨2 * j.1 + 1, by omega⟩) (.rectOut i j) := by
    refine Finset.sum_eq_single (FlowNode.rectOut i j) ?_ (fun hm ↦ absurd (mem_univ _) hm)
    intro w _ hne; apply arcVal_eq_zero
    cases w with
    | source | sink | slotIn _ _ => simp [HasAreaArc]
    | rectOut i' j' =>
      dsimp [HasAreaArc]; rintro ⟨rfl, hjj⟩
      exact hne (by congr 1; exact Fin.ext (by omega))
  have harc : HasAreaArc G (.slotIn i ⟨2 * j.1 + 1, by omega⟩) (.rectOut i j) := ⟨rfl, rfl⟩
  rw [h1, hout, arcVal_of_arc _ harc]
  have hlo := f.flow.lower_le ⟨harc⟩
  have hhi := f.flow.le_upper ⟨harc⟩
  dsimp [areaLower, areaUpper] at hlo hhi
  linarith

theorem slotOutFlow_strip {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B)
    (s : Fin (G.numLayers - 1)) (a : Fin (2 * G.layerSize (G.stripBot s) + 1)) :
    slotInFlow f (G.stripBot s) a =
      ∑ b : Fin (2 * G.layerSize (G.stripTop s) + 1),
        arcVal f.flow.toFun (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b) := by
  dsimp [slotInFlow]
  rw [sum_arcVal_in_eq_slotOut f.flow.toFun f.flow.conserve, sum_arcVal_out_strip]

theorem slotInFlow_strip {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B)
    (s : Fin (G.numLayers - 1)) (b : Fin (2 * G.layerSize (G.stripTop s) + 1)) :
    slotInFlow f (G.stripTop s) b =
      ∑ a : Fin (2 * G.layerSize (G.stripBot s) + 1),
        arcVal f.flow.toFun (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b) :=
  sum_arcVal_in_strip f.flow.toFun s b

theorem sum_slotInFlow_eq_supply {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B)
    (i : Fin G.numLayers) :
    ∑ a : Fin (2 * G.layerSize i + 1), slotInFlow f i a = B :=
  sum_layer_in_eq_supply f.flow.toFun f.flow.conserve
    (by rw [← TauCeti.BoundedFlow.val_def]; exact f.val_eq) i

theorem flowCost_eq_sum_gaps {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B) :
    f.cost = ∑ i : Fin G.numLayers,
      ∑ j : Fin (G.layerSize i - 1),
        slotInFlow f i ⟨2 * j.1 + 2, by have := G.layerSize_pos i; omega⟩ := by
  dsimp [FeasibleAreaFlow.cost]
  rw [Finset.sum_comm]
  have hterm : ∀ v : FlowNode G,
      (∑ u : FlowNode G, ∑ e : AreaArc G u v, areaCost G e * f.flow.toFun e) =
        match v with
        | .slotIn i a => if isGapSlot G i a then slotInFlow f i a else 0
        | _ => 0 := by
    intro v
    cases v with
    | source | sink | rectOut _ _ => simp [areaCost]
    | slotIn i a =>
      by_cases hg : isGapSlot G i a
      · simp only [hg, ↓reduceIte, areaCost, one_mul]; rfl
      · simp [hg, areaCost]
  simp_rw [hterm]
  let emb : G.HorizEdge ↪ FlowNode G :=
    ⟨fun e ↦ .slotIn e.1 ⟨2 * e.2.1 + 2, by have := G.layerSize_pos e.1; omega⟩,
     fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ by
       injection h with hi hfin
       subst hi
       have hval : 2 * j₁.1 + 2 = 2 * j₂.1 + 2 := by
         simpa using congrArg Fin.val (eq_of_heq hfin)
       have hj : j₁ = j₂ := Fin.ext (by omega)
       subst hj; rfl⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hg : isGapSlot G i ⟨2 * j.1 + 2, by have := G.layerSize_pos i; omega⟩ := by
      dsimp [isGapSlot]; omega
    dsimp [emb]
    exact ite_eq_left_of_eq_true _ _ (eq_true hg)
  · intro v _ hv
    cases v with
    | source | sink | rectOut _ _ => rfl
    | slotIn i a =>
      by_cases hg : isGapSlot G i a
      · exfalso
        dsimp [isGapSlot] at hg
        let e : G.HorizEdge := ⟨i, ⟨(a.1 - 2) / 2, by omega⟩⟩
        apply hv
        refine Finset.mem_map.2 ⟨e, Finset.mem_univ e, ?_⟩
        dsimp [emb, e]
        exact congrArg (FlowNode.slotIn i) (Fin.ext (by dsimp; omega))
      · simp [hg]

/-- Uncapacitated upper-bound justification (`main.tex:271`): any conserved flow assignment with
lower bounds `areaLower G`, internal rectangle upper bounds `w_{i,j}`, and sink demand `B`
automatically satisfies `f e ≤ max B 0` on every non-internal arc, so capping `areaUpper` at
`max B 0` on uncapacitated arcs is completely lossless. -/
theorem uncapacitated_flow_le_supply {G : LayeredGraph} {B : ℝ}
    (f : TauCeti.Assignment (AreaArc G) ℝ)
    (hlo : areaLower G ≤ f)
    (hrect : ∀ (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1))
      (j : Fin (G.layerSize i)) (e : AreaArc G (.slotIn i a) (.rectOut i j)),
      f e ≤ G.width i j)
    (hcons : ∀ v : FlowNode G, v ≠ .source → v ≠ .sink → TauCeti.excessAt f v = 0)
    (hval : TauCeti.excessAt f .sink = B) :
    f ≤ areaUpper G B := by
  have hf_nonneg : ∀ (u v : FlowNode G) (e : AreaArc G u v), 0 ≤ f e := by
    intro u v e
    have h1 := hlo u v e
    cases u <;> cases v <;> dsimp [areaLower] at h1
    all_goals first | exact h1 | exact le_trans (le_of_lt (G.width_pos _ _)) h1
  have harc_nonneg : ∀ u v, 0 ≤ arcVal f u v := fun u v ↦
    Finset.sum_nonneg fun e _ ↦ hf_nonneg u v e
  intro u v e
  have hsingle : ∀ (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1)) (w : FlowNode G),
      arcVal f w (.slotIn i a) ≤ B := by
    intro i a w
    calc arcVal f w (.slotIn i a)
        ≤ ∑ u' : FlowNode G, arcVal f u' (.slotIn i a) :=
          Finset.single_le_sum (fun u' _ ↦ harc_nonneg u' _) (Finset.mem_univ w)
      _ ≤ ∑ a' : Fin (2 * G.layerSize i + 1), ∑ u' : FlowNode G, arcVal f u' (.slotIn i a') :=
          Finset.single_le_sum
            (f := fun a' ↦ ∑ u' : FlowNode G, arcVal f u' (.slotIn i a'))
            (fun a' _ ↦ Finset.sum_nonneg fun u' _ ↦ harc_nonneg u' _) (Finset.mem_univ a)
      _ = B := sum_layer_in_eq_supply f hcons hval i
  cases v with
  | source => exact False.elim (by cases u <;> exact e.down)
  | slotIn i a =>
    have h1 := hsingle i a u
    have h2 : f e = arcVal f u (.slotIn i a) := (arcVal_of_arc f e.down).symm
    cases u <;> dsimp [areaUpper] <;> exact le_trans (h2.symm ▸ h1) (le_max_left B 0)
  | rectOut i j =>
    cases u with
    | slotIn i' a =>
      have hi : i' = i := e.down.1
      subst hi
      exact hrect i' a j e
    | source | sink | rectOut _ _ => exact False.elim e.down
  | sink =>
    have h1 : f e = arcVal f u .sink := (arcVal_of_arc f e.down).symm
    have h2 : arcVal f u .sink ≤ ∑ u' : FlowNode G, arcVal f u' .sink :=
      Finset.single_le_sum (fun u' _ ↦ harc_nonneg u' _) (Finset.mem_univ u)
    have hout_t : ∑ w : FlowNode G, arcVal f .sink w = 0 :=
      Finset.sum_eq_zero fun w _ ↦ arcVal_eq_zero f (by cases w <;> simp [HasAreaArc])
    rw [TauCeti.excessAt_def] at hval
    have hleB : f e ≤ B := by dsimp [arcVal] at h1 h2 hout_t; linarith
    cases u <;> dsimp [areaUpper] <;> exact le_trans hleB (le_max_left B 0)

/-! ### Row-by-row left-aligned reconstruction `reprOfFlow` (`main.tex:171`) -/

/-- Reconstruct a representation from a feasible flow by placing each layer's buffers, rectangles,
and gaps left-aligned according to their slot flows (`main.tex:171`). -/
def reprOfFlow {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B) : Representation G where
  x v := ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * G.layerSize v.1 + 1) ↦ a.1 < 2 * v.2.1 + 1),
    slotInFlow f v.1 a

private def slotPrefix {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B)
    (i : Fin G.numLayers) (m : ℕ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * G.layerSize i + 1) ↦ a.1 < m), slotInFlow f i a

private lemma slotPrefix_succ {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B)
    (i : Fin G.numLayers) (m : ℕ) (hm : m < 2 * G.layerSize i + 1) :
    slotPrefix f i (m + 1) = slotPrefix f i m + slotInFlow f i ⟨m, hm⟩ := by
  dsimp [slotPrefix]
  have hfilt :
      (Finset.univ.filter fun a : Fin (2 * G.layerSize i + 1) ↦ a.1 < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter fun a : Fin (2 * G.layerSize i + 1) ↦ a.1 < m) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨m, hm⟩ : Fin (2 * G.layerSize i + 1)) ∉
      Finset.univ.filter (fun a : Fin (2 * G.layerSize i + 1) ↦ a.1 < m) := by
    simp
  rw [hfilt, Finset.sum_insert hnotmem, add_comm]

private lemma reprOfFlow_x_eq_slotPrefix {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B)
    (i : Fin G.numLayers) (j : Fin (G.layerSize i)) :
    (reprOfFlow f).x ⟨i, j⟩ = slotPrefix f i (2 * j.1 + 1) := by rfl

private lemma reprOfFlow_rightX_eq_slotPrefix {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B)
    (i : Fin G.numLayers) (j : Fin (G.layerSize i)) :
    (reprOfFlow f).rightX ⟨i, j⟩ = slotPrefix f i (2 * j.1 + 2) := by
  rw [Representation.rightX_eq, LayeredGraph.vWidth_mk, reprOfFlow_x_eq_slotPrefix,
    slotPrefix_succ f i (2 * j.1 + 1) (by omega), slotInFlow_rect]

/-- Every horizontal gap of `reprOfFlow f` equals the flow through the corresponding gap vertex. -/
theorem gapWidth_reprOfFlow {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B)
    (e : G.HorizEdge) :
    (reprOfFlow f).gapWidth e =
      slotInFlow f e.1 ⟨2 * e.2.1 + 2, by have := G.layerSize_pos e.1; omega⟩ := by
  rcases e with ⟨i, j⟩
  rw [Representation.gapWidth_eq, LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk,
    reprOfFlow_x_eq_slotPrefix, reprOfFlow_rightX_eq_slotPrefix]
  have hstep : 2 * (j.1 + 1) + 1 = (2 * j.1 + 2) + 1 := by omega
  rw [hstep, slotPrefix_succ f i (2 * j.1 + 2) (by have := G.layerSize_pos i; omega)]
  ring

/-- The total gap length of `reprOfFlow f` equals the flow cost `f.cost` (`main.tex:169–171`). -/
theorem totalGapLength_reprOfFlow {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B) :
    (reprOfFlow f).totalGapLength = f.cost := by
  rw [Representation.totalGapLength_eq, Fintype.sum_sigma, flowCost_eq_sum_gaps]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ gapWidth_reprOfFlow f ⟨i, j⟩

/-- `reprOfFlow f` fits inside `[0, B]`. -/
theorem reprOfFlow_fitsInBox {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B) :
    (reprOfFlow f).FitsInBox B := by
  rw [Representation.fitsInBox_iff]
  rintro ⟨i, j⟩
  constructor
  · rw [reprOfFlow_x_eq_slotPrefix]
    exact Finset.sum_nonneg fun a _ ↦ slotInFlow_nonneg f i a
  · rw [reprOfFlow_rightX_eq_slotPrefix]
    calc slotPrefix f i (2 * j.1 + 2)
        ≤ ∑ a : Fin (2 * G.layerSize i + 1), slotInFlow f i a :=
          Finset.sum_le_univ_sum_of_nonneg (slotInFlow_nonneg f i)
      _ = B := sum_slotInFlow_eq_supply f i

/-- `reprOfFlow f` is a valid representation of `G` (`main.tex:171`). -/
theorem reprOfFlow_isValid {G : LayeredGraph} {B : ℝ} (f : FeasibleAreaFlow G B) :
    (reprOfFlow f).IsValid where
  noHorizOverlap := by
    rw [Representation.noHorizOverlap_iff]
    intro e
    have hgap := gapWidth_reprOfFlow f e
    have hnn := slotInFlow_nonneg f e.1 ⟨2 * e.2.1 + 2, by have := G.layerSize_pos e.1; omega⟩
    rw [Representation.gapWidth_eq] at hgap
    linarith
  fl s j j' hfl := by
    have hfl' : j'.1 + 1 = ((G.strip s).lo j).1 := (G.isFL_iff s j j').1 hfl
    rw [reprOfFlow_rightX_eq_slotPrefix, reprOfFlow_x_eq_slotPrefix]
    dsimp [slotPrefix]
    have hno_arc : ∀ (a : Fin (2 * G.layerSize (G.stripBot s) + 1))
        (b : Fin (2 * G.layerSize (G.stripTop s) + 1)),
        ¬ a.1 < 2 * j.1 + 1 → b.1 < 2 * j'.1 + 2 →
        arcVal f.flow.toFun (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b) = 0 := by
      intro a b ha hb
      apply arcVal_eq_zero
      rw [hasAreaArc_slotOutNode_slotIn_iff]
      rintro ⟨hlo, _⟩
      dsimp [slotLoAt] at hlo
      have ha0 : a.1 ≠ 0 := by omega
      simp only [ha0, ↓reduceDIte] at hlo
      have hmono : ((G.strip s).lo j).1 ≤
          ((G.strip s).lo ⟨(a.1 - 1) / 2, by
            change (a.1 - 1) / 2 < G.layerSize (G.stripBot s); omega⟩).1 :=
        (G.strip s).lo_mono (show j.1 ≤ (a.1 - 1) / 2 by omega)
      omega
    calc ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * G.layerSize (G.stripTop s) + 1) ↦
            b.1 < 2 * j'.1 + 2), slotInFlow f (G.stripTop s) b
        = ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * G.layerSize (G.stripTop s) + 1) ↦
            b.1 < 2 * j'.1 + 2),
          ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * G.layerSize (G.stripBot s) + 1) ↦
            a.1 < 2 * j.1 + 1),
            arcVal f.flow.toFun (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b) := by
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          rw [slotInFlow_strip f s b]
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
          exact hno_arc a b (fun h ↦ ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
            (Finset.mem_filter.1 hb).2
      _ = ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * G.layerSize (G.stripBot s) + 1) ↦
            a.1 < 2 * j.1 + 1),
          ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * G.layerSize (G.stripTop s) + 1) ↦
            b.1 < 2 * j'.1 + 2),
            arcVal f.flow.toFun (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b) :=
          Finset.sum_comm
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * G.layerSize (G.stripBot s) + 1) ↦
            a.1 < 2 * j.1 + 1), slotInFlow f (G.stripBot s) a := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [slotOutFlow_strip f s a]
          exact Finset.sum_le_univ_sum_of_nonneg fun b ↦ arcVal_nonneg f _ _
  fr s j j' hfr := by
    have hfr' : j'.1 = ((G.strip s).hi j).1 + 1 := (G.isFR_iff s j j').1 hfr
    rw [reprOfFlow_rightX_eq_slotPrefix, reprOfFlow_x_eq_slotPrefix]
    dsimp [slotPrefix]
    have hno_arc : ∀ (a : Fin (2 * G.layerSize (G.stripBot s) + 1))
        (b : Fin (2 * G.layerSize (G.stripTop s) + 1)),
        a.1 < 2 * j.1 + 2 → ¬ b.1 < 2 * j'.1 + 1 →
        arcVal f.flow.toFun (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b) = 0 := by
      intro a b ha hb
      apply arcVal_eq_zero
      rw [hasAreaArc_slotOutNode_slotIn_iff]
      rintro ⟨_, hhi⟩
      dsimp [slotHiAt] at hhi
      have haLast : a.1 ≠ 2 * G.layerSize (G.stripBot s) := by omega
      simp only [haLast, ↓reduceDIte] at hhi
      have hmono : ((G.strip s).hi ⟨a.1 / 2, by
          change a.1 / 2 < G.layerSize (G.stripBot s); omega⟩).1 ≤ ((G.strip s).hi j).1 :=
        (G.strip s).hi_mono (show a.1 / 2 ≤ j.1 by omega)
      omega
    calc ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * G.layerSize (G.stripBot s) + 1) ↦
            a.1 < 2 * j.1 + 2), slotInFlow f (G.stripBot s) a
        = ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * G.layerSize (G.stripBot s) + 1) ↦
            a.1 < 2 * j.1 + 2),
          ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * G.layerSize (G.stripTop s) + 1) ↦
            b.1 < 2 * j'.1 + 1),
            arcVal f.flow.toFun (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [slotOutFlow_strip f s a]
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb ↦ ?_
          exact hno_arc a b (Finset.mem_filter.1 ha).2
            (fun h ↦ hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      _ = ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * G.layerSize (G.stripTop s) + 1) ↦
            b.1 < 2 * j'.1 + 1),
          ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * G.layerSize (G.stripBot s) + 1) ↦
            a.1 < 2 * j.1 + 2),
            arcVal f.flow.toFun (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b) :=
          Finset.sum_comm
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * G.layerSize (G.stripTop s) + 1) ↦
            b.1 < 2 * j'.1 + 1), slotInFlow f (G.stripTop s) b := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [slotInFlow_strip f s b]
          exact Finset.sum_le_univ_sum_of_nonneg fun a ↦ arcVal_nonneg f _ _

/-- Linear-time reconstruction bound (`main.tex:158, 171`): computing `reprOfFlow f` via
left-to-right cumulative prefix sums on each layer requires `2 * |V| + L ≤ 3 * |V|` slot
additions (strictly linear in `|V|`). -/
theorem reprOfFlow_prefix_slot_count (G : LayeredGraph) :
    (∑ i : Fin G.numLayers, (2 * G.layerSize i + 1)) ≤ 3 * Fintype.card G.Vertex := by
  rw [G.card_vertex, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := G.layerSize_pos i
  omega

end Papers.arxiv_2108_10711
