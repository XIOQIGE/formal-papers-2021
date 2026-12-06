module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhananjay Raju, Rüdiger Ehlers, Ufuk Topcu,
   "Adapting to the Behavior of Environments with Bounded Memory", arXiv:2109.08316,
   https://arxiv.org/abs/2109.08316, DOI: https://doi.org/10.4204/EPTCS.346.4. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08316.ProductGame
public import Papers.arxiv_2109_08316.Encoding
public import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card

/-!
# Theorem 2: co-NP Containment of `k`-Transducer Liveness (Section 4)

This module proves Theorem 2 (`thm:coNPContainment`, `main.tex:554-614`) of Dhananjay Raju,
Rüdiger Ehlers, and Ufuk Topcu, *Adapting to the Behavior of Environments with Bounded Memory*
(`arXiv:2109.08316`): deciding whether a parity (or Büchi, or reachability) game `G` is
`k`-transducer live is in **co-NP**.

We implement polynomial-time bit-vector reachability and even-cycle checking on the finite product
graph `V₁ × Fin k`, prove exact soundness and completeness against the product-game
characterizations in `ProductGame`, and apply `Cslib.Complexity.mem_NP_of_check` with
`decoderTransducerCode` to place `KTransducerLiveParity`, `KTransducerLiveBuchi`, and
`KTransducerLiveReach` in `Cslib.Complexity.coNP encFinGameInstance`.

## Main definitions

* `Papers.arxiv_2109_08316.prodStepColorRaw`, `Papers.arxiv_2109_08316.prodStepRaw`: raw table
  evaluation of product-graph step color and transitions.
* `Papers.arxiv_2109_08316.prodReachMask`, `Papers.arxiv_2109_08316.prodReachMaskLe`,
  `Papers.arxiv_2109_08316.prodReachMaskUnseen`: fixed-length bit-vector reachability masks on
  the product graph.
* `Papers.arxiv_2109_08316.prodIsWinningParity`: polynomial-time parity winning-position checker
  on the product graph (also reused in Theorem 3).
* `Papers.arxiv_2109_08316.checkNotLiveParity`, `Papers.arxiv_2109_08316.checkNotLiveBuchi`,
  `Papers.arxiv_2109_08316.checkNotLiveReach`: polynomial-time NP verifiers for non-liveness.

## Main results

* `Papers.arxiv_2109_08316.prodIsWinningParity_eq_true_iff`: exact equivalence with
  `ProductWinning`.
* `Papers.arxiv_2109_08316.kTransducerLiveParity_mem_coNP`,
  `Papers.arxiv_2109_08316.kTransducerLiveBuchi_mem_coNP`, and
  `Papers.arxiv_2109_08316.kTransducerLiveReach_mem_coNP`: Theorem 2 (`thm:coNPContainment`) for
  parity, Büchi, and reachability games.
-/

public section

namespace Papers.arxiv_2109_08316

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Flat Product-Graph Indexing and Primitive Operations -/

/-- Flat product-graph index `u * g.k + m` for `(u, m) : Fin g.numV₁ × Fin g.k`. -/
@[expose]
def prodIdx (g : FinGameInstance) (um : Fin g.numV₁ × Fin g.k) : ℕ :=
  um.1.val * g.k + um.2.val

/-- Explicit arithmetic formula for `prodIdx`. -/
theorem prodIdx_eq (g : FinGameInstance) (um : Fin g.numV₁ × Fin g.k) :
    prodIdx g um = um.1.val * g.k + um.2.val := rfl

/-- Bounds on `prodIdx`. -/
theorem prodIdx_lt (g : FinGameInstance) (um : Fin g.numV₁ × Fin g.k) :
    prodIdx g um < g.numV₁ * g.k := by
  dsimp only [prodIdx]
  have hu : um.1.val + 1 ≤ g.numV₁ := um.1.isLt
  have hm : um.2.val < g.k := um.2.isLt
  have hmul : (um.1.val + 1) * g.k ≤ g.numV₁ * g.k := Nat.mul_le_mul_right g.k hu
  nlinarith

/-- Recover `u` from `prodIdx g (u, m)`. -/
theorem prodIdx_div (g : FinGameInstance) (um : Fin g.numV₁ × Fin g.k) :
    prodIdx g um / g.k = um.1.val := by
  dsimp only [prodIdx]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Fin.pos um.2), Nat.div_eq_of_lt um.2.isLt,
    Nat.zero_add]

/-- Recover `m` from `prodIdx g (u, m)`. -/
theorem prodIdx_mod (g : FinGameInstance) (um : Fin g.numV₁ × Fin g.k) :
    prodIdx g um % g.k = um.2.val := by
  dsimp only [prodIdx]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt um.2.isLt]

/-- `prodIdx g` is injective on `Fin g.numV₁ × Fin g.k`. -/
theorem prodIdx_injective (g : FinGameInstance) : Function.Injective (prodIdx g) := by
  intro p q h
  apply Prod.ext
  · apply Fin.ext
    rw [← prodIdx_div g p, ← prodIdx_div g q, h]
  · apply Fin.ext
    rw [← prodIdx_mod g p, ← prodIdx_mod g q, h]

/-- Decode any `idx < g.numV₁ * g.k` back into `Fin g.numV₁ × Fin g.k`. -/
def prodOfIdx (g : FinGameInstance) (hk : 0 < g.k) {idx : ℕ} (hidx : idx < g.numV₁ * g.k) :
    Fin g.numV₁ × Fin g.k :=
  (⟨idx / g.k, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩, ⟨idx % g.k, Nat.mod_lt idx hk⟩)

theorem prodIdx_prodOfIdx (g : FinGameInstance) (hk : 0 < g.k) {idx : ℕ}
    (hidx : idx < g.numV₁ * g.k) :
    prodIdx g (prodOfIdx g hk hidx) = idx := by
  simp only [prodIdx, prodOfIdx]
  have := Nat.div_add_mod idx g.k
  nlinarith

/-- Raw table evaluation of `productStepColor` at flat index `idx`. -/
@[expose]
def prodStepColorRaw (g : FinGameInstance) (tw : TransducerCode) (idx : ℕ) : ℕ :=
  let u := idx / g.k
  let m := idx % g.k
  let a := tw.labels.getD m 0
  let v := (g.e₁.getD u []).getD a 0
  max (g.color₁.getD u 0) (g.color₂.getD v 0)

/-- Raw table evaluation of `productStep` at flat index `idx` and `P₂` action `b`. -/
@[expose]
def prodStepRaw (g : FinGameInstance) (tw : TransducerCode) (idx b : ℕ) : ℕ :=
  let u := idx / g.k
  let m := idx % g.k
  let a := tw.labels.getD m 0
  let v := (g.e₁.getD u []).getD a 0
  let u' := (g.e₂.getD v []).getD b 0
  let m' := (tw.trans.getD m []).getD b 0
  u' * g.k + m'

/-- `prodStepColorRaw` agrees with `productStepColor` on well-formed instances. -/
theorem prodStepColorRaw_eq (g : FinGameInstance) (hwf : g.WellFormed) (tw : TransducerCode)
    (htw : tw.ValidFor g.numSigma g.numGamma g.k) (um : Fin g.numV₁ × Fin g.k) :
    prodStepColorRaw g tw (prodIdx g um) =
      productStepColor (g.toParityGame hwf) (tw.toKTransducer htw) um := by
  simp only [prodStepColorRaw, prodIdx_div, prodIdx_mod, productStepColor_eq,
    ParityGame.stepColor_eq_max,
    FinGameInstance.toParityGame_color₁, FinGameInstance.toParityGame_color₂,
    FinGameInstance.toParityGame_e₁_val, TransducerCode.toKTransducer_label_val]

/-- `prodStepRaw` agrees with `productStep` on well-formed instances. -/
theorem prodStepRaw_eq (g : FinGameInstance) (hwf : g.WellFormed) (tw : TransducerCode)
    (htw : tw.ValidFor g.numSigma g.numGamma g.k) (um : Fin g.numV₁ × Fin g.k)
    (b : Fin g.numGamma) :
    prodStepRaw g tw (prodIdx g um) b.val =
      prodIdx g (productStep (g.toParityGame hwf) (tw.toKTransducer htw) um b) := by
  rw [prodStepRaw, prodIdx_div, prodIdx_mod]
  simp only [prodIdx, productStep_eq,
    FinGameInstance.toParityGame_e₁_val, FinGameInstance.toParityGame_e₂_val,
    TransducerCode.toKTransducer_label_val, TransducerCode.toKTransducer_tr_val]

/-! ### Bit-Vector Reachability on the Product Graph -/

/-- Singleton bit-vector mask of length `n` with bit `startIdx` set. -/
@[expose]
def prodInitMask (n startIdx : ℕ) : List Bool :=
  (List.range n).map fun i => decide (i = startIdx)

/-- One Bellman–Ford / BFS frontier expansion step along transitions from vertices satisfying
`guard`. -/
@[expose]
def prodStepMaskGen (g : FinGameInstance) (tw : TransducerCode) (guard : ℕ → Bool)
    (mask : List Bool) : List Bool :=
  (List.range (g.numV₁ * g.k)).map fun idx' =>
    mask.getD idx' false ||
      (List.range (g.numV₁ * g.k)).any fun idx =>
        mask.getD idx false && guard idx &&
          (List.range g.numGamma).any fun b =>
            decide (prodStepRaw g tw idx b = idx')

/-- Iterated reachability bitmask on the product graph (`|V₁| · k` expansion steps). -/
@[expose]
def prodReachMaskGen (g : FinGameInstance) (tw : TransducerCode) (guard : ℕ → Bool)
    (startIdx : ℕ) : List Bool :=
  (prodStepMaskGen g tw guard)^[g.numV₁ * g.k] (prodInitMask (g.numV₁ * g.k) startIdx)

/-- Unrestricted reachability bitmask from `startIdx`. -/
@[expose]
def prodReachMask (g : FinGameInstance) (tw : TransducerCode) (startIdx : ℕ) : List Bool :=
  prodReachMaskGen g tw (fun _ => true) startIdx

/-- Bounded-color reachability bitmask from `startIdx` stepping only out of vertices with
`prodStepColorRaw ≤ maxCol`. -/
@[expose]
def prodReachMaskLe (g : FinGameInstance) (tw : TransducerCode) (maxCol startIdx : ℕ) :
    List Bool :=
  prodReachMaskGen g tw (fun idx => decide (prodStepColorRaw g tw idx ≤ maxCol)) startIdx

/-- Unseen-target reachability bitmask stepping only out of vertices with
`prodStepColorRaw ≠ 2`. -/
@[expose]
def prodReachMaskUnseen (g : FinGameInstance) (tw : TransducerCode) (startIdx : ℕ) : List Bool :=
  prodReachMaskGen g tw (fun idx => decide (prodStepColorRaw g tw idx ≠ 2)) startIdx

theorem prodInitMask_length (n startIdx : ℕ) : (prodInitMask n startIdx).length = n := by
  simp [prodInitMask]

theorem prodStepMaskGen_length (g : FinGameInstance) (tw : TransducerCode) (guard : ℕ → Bool)
    (mask : List Bool) :
    (prodStepMaskGen g tw guard mask).length = g.numV₁ * g.k := by
  simp [prodStepMaskGen]

theorem prodStepMaskGen_iterate_length (g : FinGameInstance) (tw : TransducerCode)
    (guard : ℕ → Bool) (startIdx steps : ℕ) :
    ((prodStepMaskGen g tw guard)^[steps] (prodInitMask (g.numV₁ * g.k) startIdx)).length =
      g.numV₁ * g.k := by
  cases steps with
  | zero => simp [prodInitMask_length]
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact prodStepMaskGen_length g tw guard _

/-- Exact characterization of `steps` frontier expansions of `prodStepMaskGen` in terms of
bounded-length guarded runs in the product graph. -/
theorem prodStepMaskGen_iterate_getD_iff (g : FinGameInstance) (hwf : g.WellFormed)
    (tw : TransducerCode) (htw : tw.ValidFor g.numSigma g.numGamma g.k)
    (guard : ℕ → Bool) (s : Fin g.numV₁ × Fin g.k) (steps : ℕ) :
    ∀ t : Fin g.numV₁ × Fin g.k,
      ((prodStepMaskGen g tw guard)^[steps] (prodInitMask (g.numV₁ * g.k) (prodIdx g s))).getD
          (prodIdx g t) false = true ↔
        ∃ bs : List (Fin g.numGamma), bs.length ≤ steps ∧
          productRun (g.toParityGame hwf) (tw.toKTransducer htw) s bs = t ∧
          ∀ i < bs.length,
            guard (prodIdx g
              (productRun (g.toParityGame hwf) (tw.toKTransducer htw) s (bs.take i))) = true := by
  set G := g.toParityGame hwf
  set T := tw.toKTransducer htw
  induction steps with
  | zero =>
    intro t
    have ht_lt : prodIdx g t < g.numV₁ * g.k := prodIdx_lt g t
    simp only [Function.iterate_zero_apply, prodInitMask, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range ht_lt, Option.map_some, Option.getD_some,
      decide_eq_true_eq]
    constructor
    · intro h
      have hst : t = s := prodIdx_injective g h
      exact ⟨[], le_rfl, by simp [hst], fun i hi => by simp at hi⟩
    · rintro ⟨bs, hlen, hrun, _⟩
      have hnil : bs = [] := List.length_eq_zero_iff.mp (by omega)
      subst hnil
      simp only [productRun_nil] at hrun
      exact congrArg (prodIdx g) hrun.symm
  | succ steps ih =>
    intro t
    have ht_lt : prodIdx g t < g.numV₁ * g.k := prodIdx_lt g t
    rw [Function.iterate_succ_apply']
    set mask := (prodStepMaskGen g tw guard)^[steps] (prodInitMask (g.numV₁ * g.k) (prodIdx g s))
    simp only [prodStepMaskGen, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range ht_lt, Option.map_some, Option.getD_some, Bool.or_eq_true,
      List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (hprev | ⟨idx, hidx_lt, ⟨hmask, hguard⟩, b, hb_lt, hstep⟩)
      · rw [← List.getD_eq_getElem?_getD] at hprev
        obtain ⟨bs, hlen, hrun, hg⟩ := (ih t).mp hprev
        exact ⟨bs, by omega, hrun, hg⟩
      · let prev := prodOfIdx g htw.k_pos hidx_lt
        have hprev_idx : prodIdx g prev = idx := prodIdx_prodOfIdx g htw.k_pos hidx_lt
        rw [← List.getD_eq_getElem?_getD, ← hprev_idx] at hmask
        obtain ⟨bs, hlen, hrun, hg⟩ := (ih prev).mp hmask
        let bFin : Fin g.numGamma := ⟨b, hb_lt⟩
        have hstep_eq : productStep G T prev bFin = t := by
          apply prodIdx_injective g
          rw [← prodStepRaw_eq g hwf tw htw prev bFin, hprev_idx]
          exact hstep
        refine ⟨bs ++ [bFin], by simp; omega, ?_, ?_⟩
        · rw [productRun_append, productRun_cons, productRun_nil, hrun, hstep_eq]
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < bs.length
          · rw [List.take_append_of_le_length hlt.le]
            exact hg i hlt
          · obtain rfl : i = bs.length := by omega
            rw [List.take_append_of_le_length le_rfl, List.take_length, hrun, hprev_idx]
            exact hguard
    · rintro ⟨bs, hlen, hrun, hg⟩
      cases hne : bs.length with
      | zero =>
        left
        rw [← List.getD_eq_getElem?_getD]
        exact (ih t).mpr ⟨bs, by omega, hrun, hg⟩
      | succ len =>
        have hbs_ne : bs ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hsplit : bs = bs.dropLast ++ [bs.getLast hbs_ne] :=
          (List.dropLast_append_getLast hbs_ne).symm
        let bs₀ := bs.dropLast
        let bFin := bs.getLast hbs_ne
        have hbs₀_len : bs₀.length = len := by simp [bs₀, hne]
        let prev := productRun G T s bs₀
        have hstep_t : productStep G T prev bFin = t := by
          rw [hsplit, productRun_append, productRun_cons, productRun_nil] at hrun
          exact hrun
        right
        refine ⟨prodIdx g prev, prodIdx_lt g prev, ⟨?_, ?_⟩, bFin.val, bFin.isLt, ?_⟩
        · rw [← List.getD_eq_getElem?_getD]
          refine (ih prev).mpr ⟨bs₀, by omega, rfl, fun i hi => ?_⟩
          have htake : bs.take i = bs₀.take i := by
            conv_lhs => rw [hsplit]
            exact List.take_append_of_le_length hi.le
          rw [← htake]
          exact hg i (by omega)
        · have htake : bs.take bs₀.length = bs₀ := by
            conv_lhs => rw [hsplit]
            rw [List.take_append_of_le_length le_rfl, List.take_length]
          have hg_last := hg bs₀.length (by omega)
          rwa [htake] at hg_last
        · rw [prodStepRaw_eq g hwf tw htw prev bFin, hstep_t]

/-- Exact soundness and completeness of `prodReachMaskGen` via pigeonhole path shortcutting. -/
theorem prodReachMaskGen_getD_iff (g : FinGameInstance) (hwf : g.WellFormed)
    (tw : TransducerCode) (htw : tw.ValidFor g.numSigma g.numGamma g.k)
    (guard : ℕ → Bool) (s t : Fin g.numV₁ × Fin g.k) :
    (prodReachMaskGen g tw guard (prodIdx g s)).getD (prodIdx g t) false = true ↔
      ∃ bs : List (Fin g.numGamma),
        productRun (g.toParityGame hwf) (tw.toKTransducer htw) s bs = t ∧
        ∀ i < bs.length,
          guard (prodIdx g
            (productRun (g.toParityGame hwf) (tw.toKTransducer htw) s (bs.take i))) = true := by
  set G := g.toParityGame hwf
  set T := tw.toKTransducer htw
  rw [prodReachMaskGen, prodStepMaskGen_iterate_getD_iff g hwf tw htw guard s (g.numV₁ * g.k) t]
  constructor
  · rintro ⟨bs, _, hrun, hg⟩
    exact ⟨bs, hrun, hg⟩
  · intro hex
    classical
    have hexN : ∃ n : ℕ, ∃ bs : List (Fin g.numGamma), bs.length = n ∧
        productRun G T s bs = t ∧
        ∀ i < bs.length, guard (prodIdx g (productRun G T s (bs.take i))) = true := by
      obtain ⟨bs, hrun, hg⟩ := hex
      exact ⟨bs.length, bs, rfl, hrun, hg⟩
    set n := Nat.find hexN
    have hn : ∃ bs : List (Fin g.numGamma), bs.length = n ∧
        productRun G T s bs = t ∧
        ∀ i < bs.length, guard (prodIdx g (productRun G T s (bs.take i))) = true :=
      Nat.find_spec hexN
    obtain ⟨bs, hlen, hrun, hg⟩ := hn
    refine ⟨bs, ?_, hrun, hg⟩
    by_contra hgt
    have hcard : Fintype.card (Fin g.numV₁ × Fin g.k) < Fintype.card (Fin (bs.length + 1)) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      omega
    obtain ⟨j₁, j₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin (bs.length + 1) => productRun G T s (bs.take j.val)) hcard
    have hlt_or : j₁.val < j₂.val ∨ j₂.val < j₁.val :=
      lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    obtain ⟨a, b, hab, hb_le, hrun_eq⟩ :
        ∃ a b : ℕ, a < b ∧ b ≤ bs.length ∧
          productRun G T s (bs.take a) = productRun G T s (bs.take b) := by
      rcases hlt_or with h | h
      · exact ⟨j₁.val, j₂.val, h, by omega, heq⟩
      · exact ⟨j₂.val, j₁.val, h, by omega, heq.symm⟩
    let bs' := bs.take a ++ bs.drop b
    have hbs'_len : bs'.length < n := by
      simp only [bs', List.length_append, List.length_take, List.length_drop]
      omega
    have hrun' : productRun G T s bs' = t := by
      rw [productRun_append, hrun_eq, ← productRun_append, List.take_append_drop]
      exact hrun
    have hg' : ∀ i < bs'.length, guard (prodIdx g (productRun G T s (bs'.take i))) = true := by
      intro i hi
      by_cases hia : i < a
      · have htake : bs'.take i = bs.take i := by
          dsimp only [bs']
          rw [List.take_append_of_le_length (by simp; omega), List.take_take,
            Nat.min_eq_left hia.le]
        rw [htake]
        exact hg i (by omega)
      · have hta : (bs.take a).length = a := List.length_take_of_le (by omega)
        have htake : bs'.take i = bs.take a ++ (bs.drop b).take (i - a) := by
          dsimp only [bs']
          rw [List.take_append, List.take_of_length_le (by omega), hta]
        have hrun_i : productRun G T s (bs'.take i) = productRun G T s (bs.take (b + (i - a))) := by
          rw [htake, productRun_append, hrun_eq, ← productRun_append,
            ← List.take_add]
        rw [hrun_i]
        have hlt_b : b + (i - a) < bs.length := by
          simp only [bs', List.length_append, List.length_take, List.length_drop] at hi
          omega
        exact hg (b + (i - a)) hlt_b
    exact Nat.find_min hexN hbs'_len ⟨bs', rfl, hrun', hg'⟩

/-- `prodReachMask` decides product-graph reachability. -/
theorem prodReachMask_getD_iff (g : FinGameInstance) (hwf : g.WellFormed)
    (tw : TransducerCode) (htw : tw.ValidFor g.numSigma g.numGamma g.k)
    (s t : Fin g.numV₁ × Fin g.k) :
    (prodReachMask g tw (prodIdx g s)).getD (prodIdx g t) false = true ↔
      ∃ bs : List (Fin g.numGamma),
        productRun (g.toParityGame hwf) (tw.toKTransducer htw) s bs = t := by
  rw [prodReachMask, prodReachMaskGen_getD_iff g hwf tw htw]
  simp

/-- `prodReachMaskLe` decides bounded-color product-graph reachability. -/
theorem prodReachMaskLe_getD_iff (g : FinGameInstance) (hwf : g.WellFormed)
    (tw : TransducerCode) (htw : tw.ValidFor g.numSigma g.numGamma g.k)
    (maxCol : ℕ) (s t : Fin g.numV₁ × Fin g.k) :
    (prodReachMaskLe g tw maxCol (prodIdx g s)).getD (prodIdx g t) false = true ↔
      ∃ bs : List (Fin g.numGamma),
        productRun (g.toParityGame hwf) (tw.toKTransducer htw) s bs = t ∧
        ∀ i < bs.length,
          productStepColor (g.toParityGame hwf) (tw.toKTransducer htw)
            (productRun (g.toParityGame hwf) (tw.toKTransducer htw) s (bs.take i)) ≤ maxCol := by
  rw [prodReachMaskLe, prodReachMaskGen_getD_iff g hwf tw htw]
  refine exists_congr fun bs => and_congr_right fun _ => forall_congr' fun i =>
    imp_congr_right fun _ => ?_
  rw [prodStepColorRaw_eq g hwf tw htw, decide_eq_true_iff]

/-- `prodReachMaskUnseen` decides `ProductReachableUnseen`. -/
theorem prodReachMaskUnseen_getD_iff (g : FinGameInstance) (hwf : g.WellFormed)
    (tw : TransducerCode) (htw : tw.ValidFor g.numSigma g.numGamma g.k)
    (t : Fin g.numV₁ × Fin g.k) :
    (prodReachMaskUnseen g tw (g.init * g.k + tw.start)).getD (prodIdx g t) false = true ↔
      ProductReachableUnseen (g.toParityGame hwf) (tw.toKTransducer htw) t := by
  have hstart : g.init * g.k + tw.start =
      prodIdx g ((g.toParityGame hwf).init, (tw.toKTransducer htw).start) := by
    simp [prodIdx]
  rw [hstart, prodReachMaskUnseen, prodReachMaskGen_getD_iff g hwf tw htw,
    productReachableUnseen_iff]
  refine exists_congr fun bs => and_congr_right fun _ => forall_congr' fun i =>
    imp_congr_right fun _ => ?_
  rw [prodStepColorRaw_eq g hwf tw htw, decide_eq_true_iff]

/-! ### Computable Parity Winning & Non-Liveness Checkers -/

/-- Polynomial-time checker for `ProductWinning G T` at flat product vertex `idx`: there exists a
reachable vertex `z` of even step color `c` with an outgoing `b`-edge returning to `z` while
keeping all intermediate step colors `≤ c`. -/
@[expose]
def prodIsWinningParity (g : FinGameInstance) (tw : TransducerCode) (idx : ℕ) : Bool :=
  let reach := prodReachMask g tw idx
  (List.range (g.numV₁ * g.k)).any fun z =>
    let c := prodStepColorRaw g tw z
    reach.getD z false && decide (c % 2 = 0) &&
      (List.range g.numGamma).any fun b =>
        (prodReachMaskLe g tw c (prodStepRaw g tw z b)).getD z false

/-- Center-witness characterization of `prodIsWinningParity`. -/
theorem prodIsWinningParity_eq_true_iff_exists_center (g : FinGameInstance) (tw : TransducerCode)
    (idx : ℕ) :
    prodIsWinningParity g tw idx = true ↔
      ∃ z < g.numV₁ * g.k,
        ((prodReachMask g tw idx).getD z false && decide (prodStepColorRaw g tw z % 2 = 0) &&
          (List.range g.numGamma).any fun b =>
            (prodReachMaskLe g tw (prodStepColorRaw g tw z) (prodStepRaw g tw z b)).getD z false) =
          true := by
  simp only [prodIsWinningParity, List.any_eq_true, List.mem_range]

/-- Exact soundness and completeness of `prodIsWinningParity` against `ProductWinning`. -/
theorem prodIsWinningParity_eq_true_iff (g : FinGameInstance) (hwf : g.WellFormed)
    (tw : TransducerCode) (htw : tw.ValidFor g.numSigma g.numGamma g.k)
    (um : Fin g.numV₁ × Fin g.k) :
    prodIsWinningParity g tw (prodIdx g um) = true ↔
      ProductWinning (g.toParityGame hwf) (tw.toKTransducer htw) um := by
  set G := g.toParityGame hwf
  set T := tw.toKTransducer htw
  rw [productWinning_iff_exists_evenCycle]
  simp only [prodIsWinningParity, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨zIdx, hzIdx_lt, ⟨hreach, heven⟩, b, hb_lt, hret⟩
    let z := prodOfIdx g htw.k_pos hzIdx_lt
    have hz_eq : prodIdx g z = zIdx := prodIdx_prodOfIdx g htw.k_pos hzIdx_lt
    let bFin : Fin g.numGamma := ⟨b, hb_lt⟩
    rw [← hz_eq] at hreach heven hret
    rw [prodReachMask_getD_iff g hwf tw htw um z] at hreach
    rw [prodStepColorRaw_eq g hwf tw htw z] at heven hret
    rw [prodStepRaw_eq g hwf tw htw z bFin,
      prodReachMaskLe_getD_iff g hwf tw htw _ (productStep G T z bFin) z] at hret
    refine ⟨z, bFin, (productReachableFrom_iff G T um z).mpr hreach, Nat.even_iff.mpr heven,
      (productReachableLe_iff G T _ _ _).mpr hret⟩
  · rintro ⟨z, bFin, hreach, hEven, hret⟩
    rw [productReachableFrom_iff] at hreach
    rw [productReachableLe_iff] at hret
    refine ⟨prodIdx g z, prodIdx_lt g z, ⟨?_, ?_⟩, bFin.val, bFin.isLt, ?_⟩
    · exact (prodReachMask_getD_iff g hwf tw htw um z).mpr hreach
    · rw [prodStepColorRaw_eq g hwf tw htw z]
      exact Nat.even_iff.mp hEven
    · rw [prodStepColorRaw_eq g hwf tw htw z, prodStepRaw_eq g hwf tw htw z bFin,
        prodReachMaskLe_getD_iff g hwf tw htw _ (productStep G T z bFin) z]
      exact hret

/-- Polynomial-time NP verifier for `KTransducerLiveParityᶜ` (non-liveness in parity games). -/
@[expose]
def checkNotLiveParity (p : FinGameInstance × TransducerCode) : Bool :=
  let g := p.1
  let tw := p.2
  if !g.wellFormedBool then true
  else
    tw.validForBool g.numSigma g.numGamma g.k &&
      let reach := prodReachMask g tw (g.init * g.k + tw.start)
      (List.range (g.numV₁ * g.k)).any fun idx =>
        reach.getD idx false && !prodIsWinningParity g tw idx

/-- Polynomial-time NP verifier for `KTransducerLiveBuchiᶜ` (non-liveness in Büchi games). -/
@[expose]
def checkNotLiveBuchi (p : FinGameInstance × TransducerCode) : Bool :=
  let g := p.1
  let tw := p.2
  if !g.wellFormedBool || !g.isBuchiBool then true
  else checkNotLiveParity (g, tw)

/-- Polynomial-time NP verifier for `KTransducerLiveReachᶜ` (non-liveness in reachability games,
`main.tex:614`). -/
@[expose]
def checkNotLiveReach (p : FinGameInstance × TransducerCode) : Bool :=
  let g := p.1
  let tw := p.2
  if !g.wellFormedBool || !g.isBuchiBool then true
  else
    tw.validForBool g.numSigma g.numGamma g.k &&
      let unseen := prodReachMaskUnseen g tw (g.init * g.k + tw.start)
      (List.range (g.numV₁ * g.k)).any fun idx =>
        unseen.getD idx false &&
          !((List.range (g.numV₁ * g.k)).any fun z =>
            (prodReachMask g tw idx).getD z false && decide (prodStepColorRaw g tw z = 2))

/-! ### Polynomial-Time Computability of Product-Graph Checkers -/

section PolyTime

open ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_binaryMax {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => max (a x) (b x)) encIn encNat := by
  have h := ite_decide (binary_le' ha hb) hb ha
  have hfn : (fun x => if a x ≤ b x then b x else a x) = fun x => max (a x) (b x) := by
    funext x
    by_cases hle : a x ≤ b x
    · simp [hle]
    · simp [hle, Nat.max_eq_left (by omega : b x ≤ a x)]
  rwa [hfn] at h

/-- `prodStepColorRaw` is polynomial-time in `(g, tw, idx)` (returning binary `encNat`). -/
@[fun_prop]
theorem computableInPolyTime_prodStepColorRaw {g : γ → FinGameInstance}
    {tw : γ → TransducerCode} {idx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => prodStepColorRaw (g x) (tw x) (idx x)) encIn encNat := by
  have hk := computableInPolyTime_k hg
  have hu := unary_div' hidx hk
  have hm := unary_mod.comp' (hidx.prod hk)
  have ha : ComputableInPolyTime (fun x => (tw x).labels.getD (idx x % (g x).k) 0)
      encIn encNat := listGetDWithInput (computableInPolyTime_twLabels htw) hm 0
  have he1Row : ComputableInPolyTime (fun x => (g x).e₁.getD (idx x / (g x).k) [])
      encIn (encList encNat) := listGetDWithInput (computableInPolyTime_e₁ hg) hu []
  have hv : ComputableInPolyTime
      (fun x => ((g x).e₁.getD (idx x / (g x).k) []).getD
        ((tw x).labels.getD (idx x % (g x).k) 0) 0) encIn encNat :=
    listGetD_binary (encA := encNat) 0 he1Row ha
  have hc1 := listGetDWithInput (computableInPolyTime_color₁ hg) hu 0
  have hc2 := listGetD_binary (encA := encNat) 0 (computableInPolyTime_color₂ hg) hv
  exact computableInPolyTime_binaryMax hc1 hc2

/-- `prodStepRaw` is polynomial-time in `(g, tw, idx, b)` (returning binary `encNat`). -/
@[fun_prop]
theorem computableInPolyTime_prodStepRaw {g : γ → FinGameInstance}
    {tw : γ → TransducerCode} {idx b : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => prodStepRaw (g x) (tw x) (idx x) (b x)) encIn encNat := by
  have hk := computableInPolyTime_k hg
  have hu := unary_div' hidx hk
  have hm := unary_mod.comp' (hidx.prod hk)
  have ha := listGetDWithInput (computableInPolyTime_twLabels htw) hm 0
  have he1Row := listGetDWithInput (computableInPolyTime_e₁ hg) hu []
  have hv := listGetD_binary (encA := encNat) 0 he1Row ha
  have he2Row := listGetD_binary (encA := encList encNat) [] (computableInPolyTime_e₂ hg) hv
  have hu' := listGetDWithInput he2Row hb 0
  have htrRow := listGetDWithInput (computableInPolyTime_twTrans htw) hm []
  have hm' := listGetDWithInput htrRow hb 0
  exact binary_add' (binary_mul.comp' (hu'.prod (unary_to_binary.comp' hk))) hm'

/-- `prodInitMask` is polynomial-time to `encBits` (for unary `n` and binary `startIdx`). -/
theorem computableInPolyTime_prodInitMask {n startIdx : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hs : ComputableInPolyTime startIdx encIn encNat) :
    ComputableInPolyTime (fun x => prodInitMask (n x) (startIdx x)) encIn encBits := by
  have hlist : ComputableInPolyTime (fun x => prodInitMask (n x) (startIdx x))
      encIn (encList encBool) := by
    refine mapWithInput (unary_range' hn) ?_
    exact decide_eq' (unary_to_binary.comp' (snd _ _)) (hs.comp' (fst _ _))
  exact (bits_encList_polyTime encBool).2.comp' hlist

/-- Generic polynomial-time computability of `prodReachMaskGen` for any polynomial-time guard. -/
theorem computableInPolyTime_prodReachMaskGen
    {g : γ → FinGameInstance} {tw : γ → TransducerCode}
    {guard : γ → ℕ → Bool} {startIdx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hguard : ComputableInPolyTime (fun q : γ × ℕ => guard q.1 q.2)
      (encPair encIn encUnary) encBool)
    (hstart : ComputableInPolyTime startIdx encIn encNat) :
    ComputableInPolyTime
      (fun x => prodReachMaskGen (g x) (tw x) (guard x) (startIdx x))
      encIn encBits := by
  have hN : ComputableInPolyTime (fun x => (g x).numV₁ * (g x).k) encIn encUnary :=
    unary_mul.comp' ((computableInPolyTime_numV₁ hg).prod (computableInPolyTime_k hg))
  have hinit : ComputableInPolyTime
      (fun x => prodInitMask ((g x).numV₁ * (g x).k) (startIdx x)) encIn encBits :=
    computableInPolyTime_prodInitMask hN hstart
  have hstep : ComputableInPolyTime
      (fun q : γ × List Bool => prodStepMaskGen (g q.1) (tw q.1) (guard q.1) q.2)
      (encPair encIn encBits) encBits := by
    let encQ := encPair encIn encBits
    have hNP : ComputableInPolyTime (fun q : γ × List Bool => (g q.1).numV₁ * (g q.1).k)
        encQ encUnary := hN.comp' (fst encIn encBits)
    have hlist : ComputableInPolyTime
        (fun q : γ × List Bool => prodStepMaskGen (g q.1) (tw q.1) (guard q.1) q.2)
        encQ (encList encBool) := by
      refine mapWithInput (unary_range' hNP) ?_
      let encQ1 := encPair encQ encUnary
      have hbit1 : ComputableInPolyTime (fun r : (γ × List Bool) × ℕ => r.1.2.getD r.2 false)
          encQ1 encBool :=
        bitsGetDWithInput ((snd encIn encBits).comp' (fst encQ encUnary)) (snd encQ encUnary) false
      have hbit2 : ComputableInPolyTime
          (fun r : (γ × List Bool) × ℕ =>
            (List.range ((g r.1.1).numV₁ * (g r.1.1).k)).any fun idx =>
              r.1.2.getD idx false && guard r.1.1 idx &&
                (List.range (g r.1.1).numGamma).any fun b =>
                  decide (prodStepRaw (g r.1.1) (tw r.1.1) idx b = r.2))
          encQ1 encBool := by
        refine anyWithInput (unary_range' (hNP.comp' (fst encQ encUnary))) ?_
        let encQ2 := encPair encQ1 encUnary
        have hgetMask : ComputableInPolyTime
            (fun s : ((γ × List Bool) × ℕ) × ℕ => s.1.1.2) encQ2 encBits :=
          ((snd encIn encBits).comp' (fst encQ encUnary)).comp' (fst encQ1 encUnary)
        have hgetIn : ComputableInPolyTime
            (fun s : ((γ × List Bool) × ℕ) × ℕ => s.1.1.1) encQ2 encIn :=
          ((fst encIn encBits).comp' (fst encQ encUnary)).comp' (fst encQ1 encUnary)
        have hm : ComputableInPolyTime
            (fun s : ((γ × List Bool) × ℕ) × ℕ => s.1.1.2.getD s.2 false) encQ2 encBool :=
          bitsGetDWithInput hgetMask (snd encQ1 encUnary) false
        have hgd : ComputableInPolyTime
            (fun s : ((γ × List Bool) × ℕ) × ℕ => guard s.1.1.1 s.2) encQ2 encBool :=
          hguard.comp' (hgetIn.prod (snd encQ1 encUnary))
        have hG : ComputableInPolyTime
            (fun s : ((γ × List Bool) × ℕ) × ℕ => (g s.1.1.1).numGamma) encQ2 encUnary :=
          computableInPolyTime_numGamma (hg.comp' hgetIn)
        have hanyB : ComputableInPolyTime
            (fun s : ((γ × List Bool) × ℕ) × ℕ =>
              (List.range (g s.1.1.1).numGamma).any fun b =>
                decide (prodStepRaw (g s.1.1.1) (tw s.1.1.1) s.2 b = s.1.2))
            encQ2 encBool := by
          refine anyWithInput (unary_range' hG) ?_
          have hst := computableInPolyTime_prodStepRaw
            (hg.comp' (hgetIn.comp' (fst encQ2 encUnary)))
            (htw.comp' (hgetIn.comp' (fst encQ2 encUnary)))
            ((snd encQ1 encUnary).comp' (fst encQ2 encUnary)) (snd encQ2 encUnary)
          have hidx' : ComputableInPolyTime
              (fun t : (((γ × List Bool) × ℕ) × ℕ) × ℕ => t.1.1.2)
              (encPair encQ2 encUnary) encNat :=
            unary_to_binary.comp' ((snd encQ encUnary).comp' ((fst encQ1 encUnary).comp'
              (fst encQ2 encUnary)))
          exact decide_eq' hst hidx'
        exact bool_and' (bool_and' hm hgd) hanyB
      exact bool_or' hbit1 hbit2
    exact (bits_encList_polyTime encBool).2.comp' hlist
  exact iterateWith (encState := encBits) (par := id)
    (step := fun x mask => prodStepMaskGen (g x) (tw x) (guard x) mask)
    id' hN hinit hstep hN.polyBounded
    (fun x i _ => by
      rw [encBits_apply]
      exact (prodStepMaskGen_iterate_length (g x) (tw x) (guard x) (startIdx x) i).le)

/-- `prodReachMask` is polynomial-time. -/
theorem computableInPolyTime_prodReachMask {g : γ → FinGameInstance}
    {tw : γ → TransducerCode} {startIdx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hstart : ComputableInPolyTime startIdx encIn encNat) :
    ComputableInPolyTime (fun x => prodReachMask (g x) (tw x) (startIdx x)) encIn encBits :=
  computableInPolyTime_prodReachMaskGen hg htw (const (encOut := encBool) true) hstart

/-- `prodReachMaskLe` is polynomial-time. -/
theorem computableInPolyTime_prodReachMaskLe {g : γ → FinGameInstance}
    {tw : γ → TransducerCode} {maxCol startIdx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hmax : ComputableInPolyTime maxCol encIn encNat)
    (hstart : ComputableInPolyTime startIdx encIn encNat) :
    ComputableInPolyTime (fun x => prodReachMaskLe (g x) (tw x) (maxCol x) (startIdx x))
      encIn encBits :=
  computableInPolyTime_prodReachMaskGen hg htw
    (binary_le'
      (computableInPolyTime_prodStepColorRaw (hg.comp' (fst encIn encUnary))
        (htw.comp' (fst encIn encUnary)) (snd encIn encUnary))
      (hmax.comp' (fst encIn encUnary)))
    hstart

/-- `prodReachMaskUnseen` is polynomial-time. -/
theorem computableInPolyTime_prodReachMaskUnseen {g : γ → FinGameInstance}
    {tw : γ → TransducerCode} {startIdx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hstart : ComputableInPolyTime startIdx encIn encNat) :
    ComputableInPolyTime (fun x => prodReachMaskUnseen (g x) (tw x) (startIdx x)) encIn encBits :=
  computableInPolyTime_prodReachMaskGen hg htw
    (bool_not.comp'
      (decide_eq'
        (computableInPolyTime_prodStepColorRaw (hg.comp' (fst encIn encUnary))
          (htw.comp' (fst encIn encUnary)) (snd encIn encUnary))
        (const (encOut := encNat) 2)))
    hstart

/-- `prodIsWinningParity` is polynomial-time. -/
theorem computableInPolyTime_prodIsWinningParity {g : γ → FinGameInstance}
    {tw : γ → TransducerCode} {idx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => prodIsWinningParity (g x) (tw x) (idx x)) encIn encBool := by
  have hN : ComputableInPolyTime (fun x => (g x).numV₁ * (g x).k) encIn encUnary :=
    unary_mul.comp' ((computableInPolyTime_numV₁ hg).prod (computableInPolyTime_k hg))
  have hreach := computableInPolyTime_prodReachMask hg htw (unary_to_binary.comp' hidx)
  refine anyWithInput (unary_range' hN) ?_
  let encP := encPair encIn encUnary
  have hg1 := hg.comp' (fst encIn encUnary)
  have htw1 := htw.comp' (fst encIn encUnary)
  have hz := snd encIn encUnary
  have hbit := bitsGetDWithInput (hreach.comp' (fst encIn encUnary)) hz false
  have hcol := computableInPolyTime_prodStepColorRaw hg1 htw1 hz
  have heven : ComputableInPolyTime
      (fun p : γ × ℕ => decide (prodStepColorRaw (g p.1) (tw p.1) p.2 % 2 = 0))
      encP encBool :=
    decide_eq' (binary_mod' hcol (const (encOut := encNat) 2)) (const (encOut := encNat) 0)
  have hret : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (List.range (g p.1).numGamma).any fun b =>
          (prodReachMaskLe (g p.1) (tw p.1) (prodStepColorRaw (g p.1) (tw p.1) p.2)
            (prodStepRaw (g p.1) (tw p.1) p.2 b)).getD p.2 false)
      encP encBool := by
    refine anyWithInput (unary_range' (computableInPolyTime_numGamma hg1)) ?_
    have hle := computableInPolyTime_prodReachMaskLe (hg1.comp' (fst _ _))
      (htw1.comp' (fst _ _)) (hcol.comp' (fst _ _))
      (computableInPolyTime_prodStepRaw (hg1.comp' (fst _ _)) (htw1.comp' (fst _ _))
        (hz.comp' (fst _ _)) (snd _ _))
    exact bitsGetDWithInput hle (hz.comp' (fst _ _)) false
  exact bool_and' (bool_and' hbit heven) hret

/-- `checkNotLiveParity` is polynomial-time computable. -/
theorem computableInPolyTime_checkNotLiveParity :
    ComputableInPolyTime checkNotLiveParity
      (encPair encFinGameInstance encTransducerCode) encBool := by
  let encP := encPair encFinGameInstance encTransducerCode
  have hg := fst encFinGameInstance encTransducerCode
  have htw := snd encFinGameInstance encTransducerCode
  have hwf := computableInPolyTime_wellFormedBool.comp' hg
  have hstart : ComputableInPolyTime
      (fun p : FinGameInstance × TransducerCode => p.1.init * p.1.k + p.2.start) encP encNat :=
    binary_add'
      (binary_mul.comp' ((computableInPolyTime_init hg).prod
        (unary_to_binary.comp' (computableInPolyTime_k hg))))
      (computableInPolyTime_twStart htw)
  have hN := unary_mul.comp' ((computableInPolyTime_numV₁ hg).prod (computableInPolyTime_k hg))
  have hreach := computableInPolyTime_prodReachMask hg htw hstart
  have hany : ComputableInPolyTime
      (fun p : FinGameInstance × TransducerCode =>
        (List.range (p.1.numV₁ * p.1.k)).any fun idx =>
          (prodReachMask p.1 p.2 (p.1.init * p.1.k + p.2.start)).getD idx false &&
            !prodIsWinningParity p.1 p.2 idx)
      encP encBool := by
    refine anyWithInput (unary_range' hN) ?_
    exact bool_and'
      (bitsGetDWithInput (hreach.comp' (fst _ _)) (snd _ _) false)
      (bool_not.comp' (computableInPolyTime_prodIsWinningParity
        (hg.comp' (fst _ _)) (htw.comp' (fst _ _)) (snd _ _)))
  exact ite' (bool_not.comp' hwf) (const (encOut := encBool) true)
    (bool_and' computableInPolyTime_validForBool hany)

/-- `checkNotLiveBuchi` is polynomial-time computable. -/
theorem computableInPolyTime_checkNotLiveBuchi :
    ComputableInPolyTime checkNotLiveBuchi
      (encPair encFinGameInstance encTransducerCode) encBool := by
  have hg := fst encFinGameInstance encTransducerCode
  have hcond := bool_or' (bool_not.comp' (computableInPolyTime_wellFormedBool.comp' hg))
    (bool_not.comp' (computableInPolyTime_isBuchiBool.comp' hg))
  exact ite' hcond (const (encOut := encBool) true) computableInPolyTime_checkNotLiveParity

/-- `checkNotLiveReach` is polynomial-time computable. -/
theorem computableInPolyTime_checkNotLiveReach :
    ComputableInPolyTime checkNotLiveReach
      (encPair encFinGameInstance encTransducerCode) encBool := by
  let encP := encPair encFinGameInstance encTransducerCode
  have hg := fst encFinGameInstance encTransducerCode
  have htw := snd encFinGameInstance encTransducerCode
  have hcond := bool_or' (bool_not.comp' (computableInPolyTime_wellFormedBool.comp' hg))
    (bool_not.comp' (computableInPolyTime_isBuchiBool.comp' hg))
  have hstart : ComputableInPolyTime
      (fun p : FinGameInstance × TransducerCode => p.1.init * p.1.k + p.2.start) encP encNat :=
    binary_add'
      (binary_mul.comp' ((computableInPolyTime_init hg).prod
        (unary_to_binary.comp' (computableInPolyTime_k hg))))
      (computableInPolyTime_twStart htw)
  have hN := unary_mul.comp' ((computableInPolyTime_numV₁ hg).prod (computableInPolyTime_k hg))
  have hunseen := computableInPolyTime_prodReachMaskUnseen hg htw hstart
  have hany : ComputableInPolyTime
      (fun p : FinGameInstance × TransducerCode =>
        (List.range (p.1.numV₁ * p.1.k)).any fun idx =>
          (prodReachMaskUnseen p.1 p.2 (p.1.init * p.1.k + p.2.start)).getD idx false &&
            !((List.range (p.1.numV₁ * p.1.k)).any fun z =>
              (prodReachMask p.1 p.2 idx).getD z false &&
                decide (prodStepColorRaw p.1 p.2 z = 2)))
      encP encBool := by
    refine anyWithInput (unary_range' hN) ?_
    have hbit := bitsGetDWithInput (hunseen.comp' (fst _ _)) (snd _ _) false
    have hcan2 : ComputableInPolyTime
        (fun q : (FinGameInstance × TransducerCode) × ℕ =>
          (List.range (q.1.1.numV₁ * q.1.1.k)).any fun z =>
            (prodReachMask q.1.1 q.1.2 q.2).getD z false &&
              decide (prodStepColorRaw q.1.1 q.1.2 z = 2))
        (encPair encP encUnary) encBool := by
      have hreachIdx := computableInPolyTime_prodReachMask
        (hg.comp' (fst _ _)) (htw.comp' (fst _ _)) (unary_to_binary.comp' (snd _ _))
      refine anyWithInput (unary_range' (hN.comp' (fst _ _))) ?_
      exact bool_and'
        (bitsGetDWithInput (hreachIdx.comp' (fst _ _)) (snd _ _) false)
        (decide_eq'
          (computableInPolyTime_prodStepColorRaw
            (hg.comp' ((fst _ _).comp' (fst _ _)))
            (htw.comp' ((fst _ _).comp' (fst _ _))) (snd _ _))
          (const (encOut := encNat) 2))
    exact bool_and' hbit (bool_not.comp' hcan2)
  exact ite' hcond (const (encOut := encBool) true)
    (bool_and' computableInPolyTime_validForBool hany)

end PolyTime

/-! ### Theorem 2: co-NP Containment (`thm:coNPContainment`) -/

private noncomputable def witnessLenPoly : Polynomial ℕ :=
  Polynomial.C 20 * (Polynomial.X + 1) ^ 3

private theorem witnessLenPoly_eval (n : ℕ) :
    witnessLenPoly.eval n = 20 * (n + 1) ^ 3 := by
  simp [witnessLenPoly]

private theorem empty_transducerCode_len_le (g : FinGameInstance) :
    (encTransducerCode ⟨0, [], []⟩).length ≤ witnessLenPoly.eval (encFinGameInstance g).length := by
  rw [witnessLenPoly_eval]
  have h2 : (encTransducerCode ⟨0, [], []⟩).length = 2 := by
    rw [encTransducerCode_apply]
    exact TransducerCode.encTransducerCode_empty_length
  rw [h2]
  have h1 : 1 ≤ ((encFinGameInstance g).length + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
  omega

private theorem valid_transducerCode_len_le {g : FinGameInstance} {tw : TransducerCode}
    (htw : tw.ValidFor g.numSigma g.numGamma g.k) :
    (encTransducerCode tw).length ≤ witnessLenPoly.eval (encFinGameInstance g).length := by
  rw [witnessLenPoly_eval]
  have hlen := length_encTransducerCode_le htw
  obtain ⟨_, _, hS, hG, hk⟩ := dims_le_encLength g
  set L := (encFinGameInstance g).length
  have h1 : g.k * (2 * g.numSigma + 1) ≤ L * (2 * L + 1) :=
    Nat.mul_le_mul hk (by omega)
  have h2 : g.numGamma * (2 * g.k + 1) ≤ L * (2 * L + 1) :=
    Nat.mul_le_mul hG (by omega)
  have h3 : g.k * (2 * (g.numGamma * (2 * g.k + 1)) + 1) ≤ L * (2 * (L * (2 * L + 1)) + 1) :=
    Nat.mul_le_mul hk (by omega)
  have h4 : L * (2 * (L * (2 * L + 1)) + 1) = 4 * L ^ 3 + 2 * L ^ 2 + L := by ring
  have h5 : 20 * (L + 1) ^ 3 = 20 * L ^ 3 + 60 * L ^ 2 + 60 * L + 20 := by ring
  have h6 : L * (2 * L + 1) = 2 * L ^ 2 + L := by ring
  omega

private theorem checkNotLiveParity_sound (g : FinGameInstance) (tw : TransducerCode)
    (h : checkNotLiveParity (g, tw) = true) : g ∈ KTransducerLiveParityᶜ := by
  rw [Set.mem_compl_iff, mem_kTransducerLiveParity_iff]
  rintro ⟨hwf, hlive⟩
  have : Nonempty (Fin g.numGamma) := ⟨⟨0, hwf.numGamma_pos⟩⟩
  have hwfB : g.wellFormedBool = true := (FinGameInstance.wellFormedBool_eq_true_iff g).mpr hwf
  simp only [checkNotLiveParity, hwfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨htwB, idx, hidx_lt, hreach, hnotWin⟩ := h
  have htw : tw.ValidFor g.numSigma g.numGamma g.k :=
    (TransducerCode.validForBool_eq_true_iff _ _ _ _).mp htwB
  let um := prodOfIdx g htw.k_pos hidx_lt
  have hum_idx : prodIdx g um = idx := prodIdx_prodOfIdx g htw.k_pos hidx_lt
  have hstart : g.init * g.k + tw.start =
      prodIdx g ((g.toParityGame hwf).init, (tw.toKTransducer htw).start) := by
    simp [prodIdx]
  rw [hstart, ← hum_idx, prodReachMask_getD_iff g hwf tw htw] at hreach
  have hwin : ProductWinning (g.toParityGame hwf) (tw.toKTransducer htw) um :=
    (isKTransducerLiveParity_iff_forall_productWinning (g.toParityGame hwf) g.k).mp hlive
      (tw.toKTransducer htw) um ((productReachable_iff _ _ _).mpr hreach)
  have htrue := (prodIsWinningParity_eq_true_iff g hwf tw htw um).mpr hwin
  rw [hum_idx, hnotWin] at htrue
  exact Bool.noConfusion htrue

private theorem checkNotLiveParity_complete (g : FinGameInstance)
    (hg : g ∈ KTransducerLiveParityᶜ) :
    ∃ tw : TransducerCode,
      checkNotLiveParity (g, tw) = true ∧
      (encTransducerCode tw).length ≤ witnessLenPoly.eval (encFinGameInstance g).length := by
  rw [Set.mem_compl_iff, mem_kTransducerLiveParity_iff] at hg
  by_cases hwf : g.WellFormed
  · have : Nonempty (Fin g.numGamma) := ⟨⟨0, hwf.numGamma_pos⟩⟩
    have hnotLive : ¬(g.toParityGame hwf).IsKTransducerLiveParity g.k := fun hl => hg ⟨hwf, hl⟩
    rw [isKTransducerLiveParity_iff_forall_productWinning] at hnotLive
    push Not at hnotLive
    obtain ⟨T, um, hreach, hnotWin⟩ := hnotLive
    let tw := TransducerCode.ofKTransducer T
    have htw : tw.ValidFor g.numSigma g.numGamma g.k := TransducerCode.validFor_ofKTransducer T
    refine ⟨tw, ?_, valid_transducerCode_len_le htw⟩
    have hwfB : g.wellFormedBool = true := (FinGameInstance.wellFormedBool_eq_true_iff g).mpr hwf
    have htwB : tw.validForBool g.numSigma g.numGamma g.k = true :=
      (TransducerCode.validForBool_eq_true_iff _ _ _ _).mpr htw
    simp only [checkNotLiveParity, hwfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, htwB,
      Bool.true_and, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨prodIdx g um, prodIdx_lt g um, ?_, ?_⟩
    · have hstart : g.init * g.k + tw.start =
          prodIdx g ((g.toParityGame hwf).init, (tw.toKTransducer htw).start) := by
        simp [prodIdx]
      rw [hstart, prodReachMask_getD_iff g hwf tw htw, TransducerCode.toKTransducer_ofKTransducer]
      exact (productReachable_iff _ _ _).mp hreach
    · by_contra hne
      have htrue : prodIsWinningParity g tw (prodIdx g um) = true :=
        Bool.eq_true_of_not_eq_false hne
      rw [prodIsWinningParity_eq_true_iff g hwf tw htw um,
        TransducerCode.toKTransducer_ofKTransducer] at htrue
      exact hnotWin htrue
  · refine ⟨⟨0, [], []⟩, ?_, empty_transducerCode_len_le g⟩
    have hwfF : g.wellFormedBool = false :=
      Bool.eq_false_iff.mpr fun h => hwf ((FinGameInstance.wellFormedBool_eq_true_iff g).mp h)
    simp [checkNotLiveParity, hwfF]

/-- **Theorem 2 (`thm:coNPContainment`, `main.tex:554-612`)**: deciding whether a parity game `G`
is `k`-transducer live is in **co-NP**. -/
theorem kTransducerLiveParity_mem_coNP :
    KTransducerLiveParity ∈ Cslib.Complexity.coNP encFinGameInstance := by
  rw [Cslib.Complexity.mem_coNP]
  exact Cslib.Complexity.mem_NP_of_check (p := witnessLenPoly) decoderTransducerCode
    computableInPolyTime_checkNotLiveParity checkNotLiveParity_sound checkNotLiveParity_complete

/-- **Theorem 2 (`thm:coNPContainment`) for Büchi games**: deciding whether a Büchi game `G` is
`k`-transducer live is in **co-NP**. -/
theorem kTransducerLiveBuchi_mem_coNP :
    KTransducerLiveBuchi ∈ Cslib.Complexity.coNP encFinGameInstance := by
  rw [Cslib.Complexity.mem_coNP]
  refine Cslib.Complexity.mem_NP_of_check (p := witnessLenPoly) decoderTransducerCode
    computableInPolyTime_checkNotLiveBuchi ?_ ?_
  · intro g tw h
    rw [Set.mem_compl_iff, mem_kTransducerLiveBuchi_iff]
    rintro ⟨hwf, hB, hlive⟩
    have hwfB : g.wellFormedBool = true := (FinGameInstance.wellFormedBool_eq_true_iff g).mpr hwf
    have hBB : g.isBuchiBool = true := (FinGameInstance.isBuchiBool_eq_true_iff g hwf).mpr hB
    simp only [checkNotLiveBuchi, hwfB, hBB, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte] at h
    have hnotP := checkNotLiveParity_sound g tw h
    rw [Set.mem_compl_iff, mem_kTransducerLiveParity_iff] at hnotP
    exact hnotP ⟨hwf, (ParityGame.isKTransducerLiveParity_iff_buchi _ hB _).mpr hlive⟩
  · intro g hg
    rw [Set.mem_compl_iff, mem_kTransducerLiveBuchi_iff] at hg
    by_cases hwf : g.WellFormed
    · by_cases hB : (g.toParityGame hwf).IsBuchiGame
      · have hnotP : g ∈ KTransducerLiveParityᶜ := by
          rw [Set.mem_compl_iff, mem_kTransducerLiveParity_iff]
          rintro ⟨hwf', hliveP⟩
          exact hg ⟨hwf, hB, (ParityGame.isKTransducerLiveParity_iff_buchi _ hB _).mp hliveP⟩
        obtain ⟨tw, hchk, hlen⟩ := checkNotLiveParity_complete g hnotP
        have hwfB : g.wellFormedBool = true :=
          (FinGameInstance.wellFormedBool_eq_true_iff g).mpr hwf
        have hBB : g.isBuchiBool = true :=
          (FinGameInstance.isBuchiBool_eq_true_iff g hwf).mpr hB
        refine ⟨tw, ?_, hlen⟩
        simpa [checkNotLiveBuchi, hwfB, hBB] using hchk
      · refine ⟨⟨0, [], []⟩, ?_, empty_transducerCode_len_le g⟩
        have hBF : g.isBuchiBool = false :=
          Bool.eq_false_iff.mpr fun h => hB ((FinGameInstance.isBuchiBool_eq_true_iff g hwf).mp h)
        simp [checkNotLiveBuchi, hBF]
    · refine ⟨⟨0, [], []⟩, ?_, empty_transducerCode_len_le g⟩
      have hwfF : g.wellFormedBool = false :=
        Bool.eq_false_iff.mpr fun h => hwf ((FinGameInstance.wellFormedBool_eq_true_iff g).mp h)
      simp [checkNotLiveBuchi, hwfF]

/-- **Theorem 2 (`thm:coNPContainment`, remark at `main.tex:614`) for reachability games**:
deciding whether a reachability game `G` is `k`-transducer live is in **co-NP**. -/
theorem kTransducerLiveReach_mem_coNP :
    KTransducerLiveReach ∈ Cslib.Complexity.coNP encFinGameInstance := by
  rw [Cslib.Complexity.mem_coNP]
  refine Cslib.Complexity.mem_NP_of_check (p := witnessLenPoly) decoderTransducerCode
    computableInPolyTime_checkNotLiveReach ?_ ?_
  · intro g tw h
    rw [Set.mem_compl_iff, mem_kTransducerLiveReach_iff]
    rintro ⟨hwf, hB, hlive⟩
    have hwfB : g.wellFormedBool = true := (FinGameInstance.wellFormedBool_eq_true_iff g).mpr hwf
    have hBB : g.isBuchiBool = true := (FinGameInstance.isBuchiBool_eq_true_iff g hwf).mpr hB
    simp only [checkNotLiveReach, hwfB, hBB, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true'] at h
    obtain ⟨htwB, idx, hidx_lt, hunseen, hno2⟩ := h
    have htw : tw.ValidFor g.numSigma g.numGamma g.k :=
      (TransducerCode.validForBool_eq_true_iff _ _ _ _).mp htwB
    let um := prodOfIdx g htw.k_pos hidx_lt
    have hum_idx : prodIdx g um = idx := prodIdx_prodOfIdx g htw.k_pos hidx_lt
    rw [← hum_idx, prodReachMaskUnseen_getD_iff g hwf tw htw um] at hunseen
    have : Nonempty (Fin g.numGamma) := ⟨⟨0, hwf.numGamma_pos⟩⟩
    have hcan := (isKTransducerLiveReach_iff_forall_canReachTwo
      (g.toParityGame hwf) hB g.k).mp hlive (tw.toKTransducer htw) um hunseen
    obtain ⟨bs, hbs⟩ := (productCanReachTwo_iff _ _ _).mp hcan
    let z := productRun (g.toParityGame hwf) (tw.toKTransducer htw) um bs
    have hz_reach : (prodReachMask g tw idx).getD (prodIdx g z) false = true := by
      rw [← hum_idx, prodReachMask_getD_iff g hwf tw htw um z]
      exact ⟨bs, rfl⟩
    have hz_col : prodStepColorRaw g tw (prodIdx g z) = 2 := by
      rw [prodStepColorRaw_eq g hwf tw htw z]
      exact hbs
    have hex2 : ((List.range (g.numV₁ * g.k)).any fun zIdx =>
        (prodReachMask g tw idx).getD zIdx false && decide (prodStepColorRaw g tw zIdx = 2)) =
        true := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨prodIdx g z, prodIdx_lt g z, hz_reach, hz_col⟩
    rw [hno2] at hex2
    exact Bool.noConfusion hex2
  · intro g hg
    rw [Set.mem_compl_iff, mem_kTransducerLiveReach_iff] at hg
    by_cases hwf : g.WellFormed
    · by_cases hB : (g.toParityGame hwf).IsBuchiGame
      · have : Nonempty (Fin g.numGamma) := ⟨⟨0, hwf.numGamma_pos⟩⟩
        have hnotLive : ¬(g.toParityGame hwf).IsKTransducerLiveReach g.k :=
          fun hl => hg ⟨hwf, hB, hl⟩
        rw [isKTransducerLiveReach_iff_forall_canReachTwo (g.toParityGame hwf) hB g.k] at hnotLive
        push Not at hnotLive
        obtain ⟨T, um, hunseen, hcant⟩ := hnotLive
        let tw := TransducerCode.ofKTransducer T
        have htw : tw.ValidFor g.numSigma g.numGamma g.k := TransducerCode.validFor_ofKTransducer T
        refine ⟨tw, ?_, valid_transducerCode_len_le htw⟩
        have hwfB : g.wellFormedBool = true :=
          (FinGameInstance.wellFormedBool_eq_true_iff g).mpr hwf
        have hBB : g.isBuchiBool = true :=
          (FinGameInstance.isBuchiBool_eq_true_iff g hwf).mpr hB
        have htwB : tw.validForBool g.numSigma g.numGamma g.k = true :=
          (TransducerCode.validForBool_eq_true_iff _ _ _ _).mpr htw
        simp only [checkNotLiveReach, hwfB, hBB, Bool.not_true, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, htwB, Bool.true_and, List.any_eq_true, List.mem_range, Bool.and_eq_true,
          Bool.not_eq_true']
        refine ⟨prodIdx g um, prodIdx_lt g um, ?_, ?_⟩
        · rw [prodReachMaskUnseen_getD_iff g hwf tw htw um,
            TransducerCode.toKTransducer_ofKTransducer]
          exact hunseen
        · by_contra hne
          have htrue : ((List.range (g.numV₁ * g.k)).any fun zIdx =>
              (prodReachMask g tw (prodIdx g um)).getD zIdx false &&
                decide (prodStepColorRaw g tw zIdx = 2)) = true :=
            Bool.eq_true_of_not_eq_false hne
          simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at htrue
          obtain ⟨zIdx, hz_lt, hreach, hcol⟩ := htrue
          let z := prodOfIdx g htw.k_pos hz_lt
          have hz_eq : prodIdx g z = zIdx := prodIdx_prodOfIdx g htw.k_pos hz_lt
          rw [← hz_eq, prodReachMask_getD_iff g hwf tw htw um z,
            TransducerCode.toKTransducer_ofKTransducer] at hreach
          rw [← hz_eq, prodStepColorRaw_eq g hwf tw htw z,
            TransducerCode.toKTransducer_ofKTransducer] at hcol
          obtain ⟨bs, hbs⟩ := hreach
          exact hcant ((productCanReachTwo_iff _ _ _).mpr ⟨bs, hbs.symm ▸ hcol⟩)
      · refine ⟨⟨0, [], []⟩, ?_, empty_transducerCode_len_le g⟩
        have hBF : g.isBuchiBool = false :=
          Bool.eq_false_iff.mpr fun h => hB ((FinGameInstance.isBuchiBool_eq_true_iff g hwf).mp h)
        simp [checkNotLiveReach, hBF]
    · refine ⟨⟨0, [], []⟩, ?_, empty_transducerCode_len_le g⟩
      have hwfF : g.wellFormedBool = false :=
        Bool.eq_false_iff.mpr fun h => hwf ((FinGameInstance.wellFormedBool_eq_true_iff g).mp h)
      simp [checkNotLiveReach, hwfF]

end Papers.arxiv_2109_08316
