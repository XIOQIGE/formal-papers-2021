module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande, "Nash Social Welfare for 2-value
   Instances", arXiv:2106.14816, https://arxiv.org/abs/2106.14816. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14816.Correctness
public import Papers.arxiv_2106_14816.PolyTimeBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Exact Algorithm for Integral 2-Value NSW (Theorem 10)

Formalizes the full three-phase multi-tape Turing-machine polynomial-time algorithm
`twoValueMaxNSWList` for integral 2-value instances (`(n, m, p, heavy)` with `n, m` in unary and
`p` in binary) and proves **Theorem 10** (`\label{IntegerResult}`, `main.tex:102-104, 818-820`).

## Main definitions

* `effHeavyMatrix`, `agentUtilList`, `minUtilAgentList`, `phase2StepList`, `phase2List`,
  `phase3OrderList`, `maxMinIdxList`, `minMaxIdxList`, `phase3StepList`, `twoValueMaxNSWList`:
  list-level implementation of Algorithm 2 (`TwoValueMaxNSW`).

## Main results

* `twoValueMaxNSWList_polyTime`: `Turing.MultiTapeTM.ComputableInPolyTime twoValueMaxNSWList
  encIntegralInstance encAlloc` (strongly polynomial in `n`, `m`, and binary bit-length of `p`).
* `twoValueMaxNSWList_isMaxNashWelfare`: on every `WellFormedIntegralInstance`,
  `decodeAlloc n m (twoValueMaxNSWList inst)` maximizes Nash social welfare.
* `theorem_10_integerResult` (`\label{IntegerResult}`, `main.tex:102-104, 818-820`): existence of
  a polynomial-time multi-tape TM algorithm solving integral 2-value NSW exactly.
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM

section Phase2And3List

/-! ### Effective Heavy Matrix and Binary Agent Utility -/

/-- Effective heavy incidence matrix: when `p ≤ 1`, every good has weight `1 = p` for every agent,
so we normalize to the all-`true` `n × m` matrix; when `1 < p`, we use `heavy` directly. -/
def effHeavyMatrix (n m p : ℕ) (heavy : List (List Bool)) : List (List Bool) :=
  if p ≤ 1 then List.replicate n (List.replicate m true) else heavy

theorem effHeavyMatrix_decode {n m p : ℕ} {heavy : List (List Bool)} (hp : 1 ≤ p) :
    decodeIntegralValuation n m p (effHeavyMatrix n m p heavy) =
      decodeIntegralValuation n m p heavy := by
  have hw : (decodeIntegralValuation n m p (effHeavyMatrix n m p heavy)).weight =
      (decodeIntegralValuation n m p heavy).weight := by
    funext i g
    rw [decodeIntegralValuation_weight, decodeIntegralValuation_weight]
    unfold effHeavyMatrix
    split_ifs <;> omega
  cases h1 : decodeIntegralValuation n m p (effHeavyMatrix n m p heavy)
  cases h2 : decodeIntegralValuation n m p heavy
  rw [h1, h2] at hw
  simp only at hw
  subst hw
  rfl

theorem effHeavyMatrix_iff {n m p : ℕ} {heavy : List (List Bool)}
    (i : Fin n) (g : Fin m) :
    (decodeIntegralValuation n m p (effHeavyMatrix n m p heavy)).weight i g = (p : ℤ) ↔
      heavyEdge (effHeavyMatrix n m p heavy) i.1 g.1 = true := by
  rw [decodeIntegralValuation_weight]
  unfold effHeavyMatrix
  by_cases hle : p ≤ 1
  · rw [ite_eq_left hle]
    have htr : heavyEdge (List.replicate n (List.replicate m true)) i.1 g.1 = true := by
      have hrow :
          (List.replicate n (List.replicate m true)).getD i.1 [] = List.replicate m true := by
        rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_replicate]
      rw [heavyEdge_eq, hrow, List.getD_eq_getElem _ _ (by simp [g.2]), List.getElem_replicate]
    rw [htr]; simp
  · rw [ite_eq_right hle]
    cases hhe : heavyEdge heavy i.1 g.1
    · simp; omega
    · simp

/-- Exact agent utility `heavyDeg * p + lightDeg` computed in binary `ℕ`. -/
def agentUtilList (p : ℕ) (heavy : List (List Bool)) (assign : List (Option ℕ)) (i : ℕ) : ℕ :=
  let hDeg := (List.range assign.length).countP fun g =>
    (assign.getD g none == some i) && heavyEdge heavy i g
  let lDeg := (List.range assign.length).countP fun g =>
    (assign.getD g none == some i) && !(heavyEdge heavy i g)
  hDeg * p + lDeg

theorem agentUtilList_eq_bundleVal {n m p : ℕ} {heavy : List (List Bool)}
    {assign : List (Option ℕ)} (hv : ValidAssign n m assign)
    (hiff : ∀ (i : Fin n) (g : Fin m),
      (decodeIntegralValuation n m p heavy).weight i g = (p : ℤ) ↔
        heavyEdge heavy i.1 g.1 = true)
    (i : Fin n) :
    ((agentUtilList p heavy assign i.1 : ℕ) : ℤ) =
      (decodeIntegralValuation n m p heavy).bundleVal i ((decodeAlloc n m assign).bundle i) := by
  set W := decodeIntegralValuation n m p heavy
  set A := decodeAlloc n m assign
  have h2v := decodeIntegralValuation_isTwoValue n m p heavy
  rw [bundleVal_eq_heavy_add_light h2v A i]
  have hcnt (pred : ℕ → Bool) :
      (List.range assign.length).countP pred =
        (Finset.univ.filter fun g : Fin m => pred g.1 = true).card := by
    rw [hv.1, List.countP_eq_length_filter]
    have hmap : List.range m = (List.finRange m).map Fin.val := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2; simp
    rw [hmap, List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1; ext g; simp
  have hH : (List.range assign.length).countP
        (fun g => (assign.getD g none == some i.1) && heavyEdge heavy i.1 g) =
      heavyDegree W (p : ℤ) A i := by
    rw [hcnt, heavyDegree_eq_card_heavyPart]
    congr 1; ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
    rw [mem_heavyPart_bundle, mem_decodeAlloc_bundle, hiff i g]
  have hL : (List.range assign.length).countP
        (fun g => (assign.getD g none == some i.1) && !(heavyEdge heavy i.1 g)) =
      (lightBundle W (p : ℤ) A i).card := by
    rw [hcnt]
    congr 1; ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true']
    rw [mem_lightBundle, mem_decodeAlloc_bundle]
    have hne : W.weight i g ≠ (p : ℤ) ↔ heavyEdge heavy i.1 g.1 = false := by
      rw [ne_eq, hiff i g]
      cases heavyEdge heavy i.1 g.1 <;> simp
    rw [hne]
  unfold agentUtilList
  dsimp only
  rw [hH, hL]
  push_cast
  rfl

/-- Minimum-utility agent index (`< n` when `0 < n`), breaking ties by largest index. -/
def minUtilAgentList (n p : ℕ) (heavy : List (List Bool)) (assign : List (Option ℕ)) : ℕ :=
  ((List.range n).reverse.find? fun i =>
    (List.range n).all fun j =>
      decide (agentUtilList p heavy assign i ≤ agentUtilList p heavy assign j)).getD 0

theorem minUtilAgentList_le (n p : ℕ) (heavy : List (List Bool)) (assign : List (Option ℕ)) :
    minUtilAgentList n p heavy assign ≤ n := by
  unfold minUtilAgentList
  cases hf : (List.range n).reverse.find? (fun i =>
      (List.range n).all fun j =>
        decide (agentUtilList p heavy assign i ≤ agentUtilList p heavy assign j)) with
  | none => simp
  | some k =>
    simp only [Option.getD_some]
    have hmem := List.mem_range.1 (List.mem_reverse.1 (List.mem_of_find?_eq_some hf))
    omega

theorem minUtilAgentList_spec {n m p : ℕ} {heavy : List (List Bool)}
    {assign : List (Option ℕ)} (hn : 0 < n) (hv : ValidAssign n m assign)
    (hiff : ∀ (i : Fin n) (g : Fin m),
      (decodeIntegralValuation n m p heavy).weight i g = (p : ℤ) ↔
        heavyEdge heavy i.1 g.1 = true) :
    let k := minUtilAgentList n p heavy assign
    ∃ hk : k < n,
      (decodeIntegralValuation n m p heavy).bundleVal ⟨k, hk⟩
          ((decodeAlloc n m assign).bundle ⟨k, hk⟩) =
        minUtility (decodeIntegralValuation n m p heavy) (decodeAlloc n m assign) hn := by
  set W := decodeIntegralValuation n m p heavy
  set A := decodeAlloc n m assign
  obtain ⟨i₀, hi₀⟩ := exists_eq_minUtility W A hn
  have hi₀_all : ((List.range n).all fun j =>
      decide (agentUtilList p heavy assign i₀.1 ≤ agentUtilList p heavy assign j)) = true := by
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [decide_eq_true_eq]
    have h1 := agentUtilList_eq_bundleVal hv hiff i₀
    have h2 := agentUtilList_eq_bundleVal hv hiff ⟨j, hj⟩
    have hle := minUtility_le W A hn ⟨j, hj⟩
    rw [← hi₀] at hle
    dsimp only [W, A] at hle h2
    omega
  have hne : ((List.range n).reverse.find? fun i =>
      (List.range n).all fun j =>
        decide (agentUtilList p heavy assign i ≤ agentUtilList p heavy assign j)) ≠ none := by
    intro hnone
    have h1 := List.find?_eq_none.1 hnone i₀.1 (List.mem_reverse.2 (List.mem_range.2 i₀.2))
    rw [hi₀_all] at h1; exact h1 rfl
  cases hf : (List.range n).reverse.find? (fun i =>
      (List.range n).all fun j =>
        decide (agentUtilList p heavy assign i ≤ agentUtilList p heavy assign j)) with
  | none => exact absurd hf hne
  | some k =>
    have hk : k < n := List.mem_range.1 (List.mem_reverse.1 (List.mem_of_find?_eq_some hf))
    have hfsome := List.find?_some hf
    have hall := List.all_eq_true.1 hfsome
    have hEq : minUtilAgentList n p heavy assign = k := by simp [minUtilAgentList, hf]
    dsimp only; rw [hEq]
    refine ⟨hk, le_antisymm ?_ (minUtility_le W A hn ⟨k, hk⟩)⟩
    have hleN := of_decide_eq_true (hall i₀.1 (List.mem_range.2 i₀.2))
    have h1 := agentUtilList_eq_bundleVal hv hiff ⟨k, hk⟩
    have h2 := agentUtilList_eq_bundleVal hv hiff i₀
    dsimp only [W, A] at hi₀ h1 ⊢
    omega

/-! ### Phase 2 and Phase 3 List Definitions -/

/-- One greedy light-good step of Phase 2 (`main.tex:687-691`). -/
def phase2StepList (n p : ℕ) (heavy : List (List Bool))
    (assign : List (Option ℕ)) (g : ℕ) : List (Option ℕ) :=
  if (assign.getD g none).isSome then assign
  else listSet assign g (some (minUtilAgentList n p heavy assign))

/-- Phase 2 (`main.tex:686-691`) starting from Phase 1 on `effHeavyMatrix`. -/
def phase2List (n m p : ℕ) (heavy : List (List Bool)) : List (Option ℕ) :=
  let eff := effHeavyMatrix n m p heavy
  (List.range m).foldl (phase2StepList n p eff) (binaryMaxNSWList n m eff)

/-- Stable merge-sort agent ordering `ord` with nondecreasing utilities at the start of Phase 3. -/
def phase3OrderList (n p : ℕ) (heavy : List (List Bool)) (assign : List (Option ℕ)) : List ℕ :=
  (List.range n).mergeSort fun i j =>
    decide (agentUtilList p heavy assign i ≤ agentUtilList p heavy assign j)

/-- Largest index `k < n` in `ord` attaining `u_{ord[0]}(assign)`. -/
def maxMinIdxList (n p : ℕ) (heavy : List (List Bool)) (ord : List ℕ)
    (assign : List (Option ℕ)) : ℕ :=
  let u0 := agentUtilList p heavy assign (ord.getD 0 0)
  ((List.range n).reverse.find? fun idx =>
    let u := agentUtilList p heavy assign (ord.getD idx 0)
    decide (u ≤ u0) && decide (u0 ≤ u)).getD 0

/-- Smallest index `t < n` in `ord` attaining `u_{ord[n-1]}(assign)`. -/
def minMaxIdxList (n p : ℕ) (heavy : List (List Bool)) (ord : List ℕ)
    (assign : List (Option ℕ)) : ℕ :=
  let uMax := agentUtilList p heavy assign (ord.getD (n - 1) 0)
  ((List.range n).find? fun idx =>
    let u := agentUtilList p heavy assign (ord.getD idx 0)
    decide (u ≤ uMax) && decide (uMax ≤ u)).getD (n - 1)

/-- Single Phase 3 reallocation step (`main.tex:695-701`) on list-encoded allocations. -/
def phase3StepList (n m p : ℕ) (heavy : List (List Bool)) (ord : List ℕ)
    (assign : List (Option ℕ)) : List (Option ℕ) :=
  let u0 := agentUtilList p heavy assign (ord.getD 0 0)
  let uMax := agentUtilList p heavy assign (ord.getD (n - 1) 0)
  if p * u0 + p < uMax then
    let kAgent := ord.getD (maxMinIdxList n p heavy ord assign) 0
    let tAgent := ord.getD (minMaxIdxList n p heavy ord assign) 0
    ((List.range m).find? fun g => assign.getD g none == some tAgent).elim assign fun g =>
      listSet assign g (some kAgent)
  else assign

/-- Full list-level Algorithm 2 (`TwoValueMaxNSW`, `main.tex:675-704`) operating on
`IntegralInstance = (n, m, p, heavy)`. -/
def twoValueMaxNSWList (inst : IntegralInstance) : List (Option ℕ) :=
  let (n, m, p, heavy) := inst
  let eff := effHeavyMatrix n m p heavy
  let a2 := phase2List n m p heavy
  let ord := phase3OrderList n p eff a2
  (phase3StepList n m p eff ord)^[m] a2

/-! ### Polynomial-Time Certificates for Phases 2 & 3 -/

private theorem inst_n_pt :
    ComputableInPolyTime (fun x : IntegralInstance => x.1) encIntegralInstance encUnary :=
  ComputableInPolyTime.fst _ _

private theorem inst_m_pt :
    ComputableInPolyTime (fun x : IntegralInstance => x.2.1) encIntegralInstance encUnary :=
  (ComputableInPolyTime.snd _ _).fst'

private theorem inst_p_pt :
    ComputableInPolyTime (fun x : IntegralInstance => x.2.2.1) encIntegralInstance encNat :=
  (ComputableInPolyTime.snd _ _).snd'.fst'

private theorem inst_h_pt :
    ComputableInPolyTime (fun x : IntegralInstance => x.2.2.2) encIntegralInstance encHeavyMatrix :=
  (ComputableInPolyTime.snd _ _).snd'.snd'

private theorem effHeavyMatrix_polyTime :
    ComputableInPolyTime (fun x : IntegralInstance => effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2)
      encIntegralInstance encHeavyMatrix := by
  unfold effHeavyMatrix
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.binary_le' inst_p_pt (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.replicate inst_n_pt
      (ComputableInPolyTime.replicate inst_m_pt (ComputableInPolyTime.const true)))
    inst_h_pt

private theorem agentUtilList_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → ℕ} {heavy : γ → List (List Bool)} {assign : γ → List (Option ℕ)} {i : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hH : ComputableInPolyTime heavy encIn encHeavyMatrix)
    (ha : ComputableInPolyTime assign encIn encAlloc)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => agentUtilList (p x) (heavy x) (assign x) (i x))
      encIn encNat := by
  unfold agentUtilList
  have hlen : ComputableInPolyTime (fun x => (assign x).length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encOption encUnary)).comp ha
  have hrng : ComputableInPolyTime (fun x => List.range (assign x).length)
      encIn (encList encUnary) := ComputableInPolyTime.range.comp hlen
  have f1 : ComputableInPolyTime (fun q : γ × ℕ => q.1) (encPair encIn encUnary) encIn :=
    ComputableInPolyTime.fst _ _
  have f2 : ComputableInPolyTime (fun q : γ × ℕ => q.2) (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hown : ComputableInPolyTime
      (fun q : γ × ℕ => (assign q.1).getD q.2 none == some (i q.1))
      (encPair encIn encUnary) encBool :=
    ComputableInPolyTime.beq
      (ComputableInPolyTime.listGetDWithInput (ha.comp f1) f2 none)
      ((ComputableInPolyTime.optionSome encUnary).comp (hi.comp f1))
  have hhe : ComputableInPolyTime (fun q : γ × ℕ => heavyEdge (heavy q.1) (i q.1) q.2)
      (encPair encIn encUnary) encBool :=
    heavyEdge_polyTime (hH.comp f1) (hi.comp f1) f2
  have hDeg : ComputableInPolyTime
      (fun x => (List.range (assign x).length).countP fun g =>
        ((assign x).getD g none == some (i x)) && heavyEdge (heavy x) (i x) g)
      encIn encUnary :=
    ComputableInPolyTime.countPWithInput hrng (ComputableInPolyTime.bool_and' hown hhe)
  have lDeg : ComputableInPolyTime
      (fun x => (List.range (assign x).length).countP fun g =>
        ((assign x).getD g none == some (i x)) && !(heavyEdge (heavy x) (i x) g))
      encIn encUnary :=
    ComputableInPolyTime.countPWithInput hrng
      (ComputableInPolyTime.bool_and' hown (ComputableInPolyTime.bool_not.comp hhe))
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.unary_to_binary.comp hDeg) hp)
    (ComputableInPolyTime.unary_to_binary.comp lDeg)

private theorem minUtilAgentList_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {n p : γ → ℕ} {heavy : γ → List (List Bool)} {assign : γ → List (Option ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hp : ComputableInPolyTime p encIn encNat)
    (hH : ComputableInPolyTime heavy encIn encHeavyMatrix)
    (ha : ComputableInPolyTime assign encIn encAlloc) :
    ComputableInPolyTime (fun x => minUtilAgentList (n x) (p x) (heavy x) (assign x))
      encIn encUnary := by
  unfold minUtilAgentList
  have hrev : ComputableInPolyTime (fun x => (List.range (n x)).reverse)
      encIn (encList encUnary) :=
    ComputableInPolyTime.listReverseWithInput (ComputableInPolyTime.range.comp hn)
  have f1 : ComputableInPolyTime (fun q : γ × ℕ => q.1) (encPair encIn encUnary) encIn :=
    ComputableInPolyTime.fst _ _
  have f2 : ComputableInPolyTime (fun q : γ × ℕ => q.2) (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hall : ComputableInPolyTime
      (fun q : γ × ℕ => (List.range (n q.1)).all fun j =>
        decide (agentUtilList (p q.1) (heavy q.1) (assign q.1) q.2 ≤
          agentUtilList (p q.1) (heavy q.1) (assign q.1) j))
      (encPair encIn encUnary) encBool := by
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp (hn.comp f1)) ?_
    have g1 : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => r.1)
        (encPair (encPair encIn encUnary) encUnary) (encPair encIn encUnary) :=
      ComputableInPolyTime.fst _ _
    have g2 : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => r.2)
        (encPair (encPair encIn encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.binary_le'
      (agentUtilList_polyTime (hp.comp (f1.comp g1)) (hH.comp (f1.comp g1))
        (ha.comp (f1.comp g1)) (f2.comp g1))
      (agentUtilList_polyTime (hp.comp (f1.comp g1)) (hH.comp (f1.comp g1))
        (ha.comp (f1.comp g1)) g2)
  exact ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.findWithInput hrev hall) (ComputableInPolyTime.const 0)

private abbrev P2Par := ℕ × ℕ × List (List Bool)
private abbrev encP2Par : P2Par ↪ List Bool :=
  encPair encUnary (encPair encNat encHeavyMatrix)

private theorem phase2List_polyTime :
    ComputableInPolyTime (fun x : IntegralInstance => phase2List x.1 x.2.1 x.2.2.1 x.2.2.2)
      encIntegralInstance encAlloc := by
  unfold phase2List
  have hpar : ComputableInPolyTime
      (fun x : IntegralInstance => (x.1, x.2.2.1, effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2))
      encIntegralInstance encP2Par :=
    inst_n_pt.prod (inst_p_pt.prod effHeavyMatrix_polyTime)
  have hlist : ComputableInPolyTime (fun x : IntegralInstance => List.range x.2.1)
      encIntegralInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp inst_m_pt
  have hbinArg : ComputableInPolyTime
      (fun x : IntegralInstance => (x.1, x.2.1, effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2))
      encIntegralInstance encBinaryInstance :=
    inst_n_pt.prod (inst_m_pt.prod effHeavyMatrix_polyTime)
  have hinit : ComputableInPolyTime
      (fun x : IntegralInstance =>
        binaryMaxNSWList x.1 x.2.1 (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2))
      encIntegralInstance encAlloc :=
    binaryMaxNSWList_polyTime.comp' hbinArg
  have hstep : ComputableInPolyTime
      (fun q : (P2Par × List (Option ℕ)) × ℕ =>
        phase2StepList q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair encP2Par encAlloc) encUnary) encAlloc := by
    unfold phase2StepList
    let ES := encPair (encPair encP2Par encAlloc) encUnary
    have s1 : ComputableInPolyTime (fun q : (P2Par × List (Option ℕ)) × ℕ => q.1)
        ES (encPair encP2Par encAlloc) := ComputableInPolyTime.fst _ _
    have s2 : ComputableInPolyTime (fun q : (P2Par × List (Option ℕ)) × ℕ => q.2)
        ES encUnary := ComputableInPolyTime.snd _ _
    have s_p : ComputableInPolyTime (fun q : (P2Par × List (Option ℕ)) × ℕ => q.1.1)
        ES encP2Par := s1.fst'
    have s_a : ComputableInPolyTime (fun q : (P2Par × List (Option ℕ)) × ℕ => q.1.2)
        ES encAlloc := s1.snd'
    refine ComputableInPolyTime.ite'
      (ComputableInPolyTime.optionIsSome (ComputableInPolyTime.listGetDWithInput s_a s2 none))
      s_a ?_
    exact listSet_polyTime s_a s2
      ((ComputableInPolyTime.optionSome encUnary).comp
        (minUtilAgentList_polyTime s_p.fst' s_p.snd'.fst' s_p.snd'.snd' s_a))
  let inv : IntegralInstance → List ℕ → List (Option ℕ) → Prop :=
    fun x _ assign =>
      assign.length = x.2.1 ∧ ∀ e ∈ assign, ∀ i : ℕ, e = some i → i ≤ x.1
  have hsize : PolyBounded (fun x : IntegralInstance => (encIntegralInstance x).length)
      (fun x => x.2.1 * (2 * (x.1 + 1) + 1)) := by
    have hn : PolyBounded (fun x : IntegralInstance => (encIntegralInstance x).length)
        (fun x => x.1) :=
      PolyBounded.self.mono fun x => by
        have h := length_le_encPair_left encUnary
          (encPair encUnary (encPair encNat encHeavyMatrix)) x
        simpa only [encUnary_apply, List.length_replicate] using h
    have hm : PolyBounded (fun x : IntegralInstance => (encIntegralInstance x).length)
        (fun x => x.2.1) :=
      PolyBounded.self.mono fun x => by
        have h1 := length_le_encPair_right encUnary
          (encPair encUnary (encPair encNat encHeavyMatrix)) x
        have h2 := length_le_encPair_left encUnary (encPair encNat encHeavyMatrix) x.2
        simp only [encUnary_apply, List.length_replicate] at h2
        exact h2.trans h1
    exact hm.mul (((PolyBounded.const 2).mul (hn.add (PolyBounded.const 1))).add
      (PolyBounded.const 1))
  refine (ComputableInPolyTime.foldlWith_spec
    (par := fun x : IntegralInstance => (x.1, x.2.2.1, effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2))
    (list := fun x => List.range x.2.1)
    (init := fun x => binaryMaxNSWList x.1 x.2.1 (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2))
    (step := fun p assign g => phase2StepList p.1 p.2.1 p.2.2 assign g)
    hpar hlist hinit hstep inv ?_ ?_ hsize ?_).1
  · intro x
    have hv : ValidAssign x.1 x.2.1
        (binaryMaxNSWList x.1 x.2.1 (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2)) := by
      have h0 : ValidAssign x.1 x.2.1
          (initMaxHeavyList x.1 x.2.1 (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2)) :=
        initMaxHeavyList_valid _ _ _
      -- Reuse `binaryMaxNSWList` invariant via `binaryMaxNSWList_spec` on `p = 2`!
      -- Wait: `binaryMaxNSWList` doesn't depend on `p`, and for `p = 2`, `hiff` holds!
      have hiff2 : ∀ (i : Fin x.1) (g : Fin x.2.1),
          (decodeIntegralValuation x.1 x.2.1 2
            (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2)).weight i g = (2 : ℤ) ↔
          heavyEdge (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2) i.1 g.1 = true := by
        intro i g
        rw [decodeIntegralValuation_weight]
        cases heavyEdge (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2) i.1 g.1 <;> simp
      exact (binaryMaxNSWList_spec hiff2).1
    exact ⟨hv.1, fun e he i hEq => Nat.le_of_lt (hv.2 e he i hEq)⟩
  · intro x _ assign g _ hinv
    unfold phase2StepList
    split_ifs
    · exact hinv
    · refine ⟨by rw [listSet_length, hinv.1], fun e he i hEq => ?_⟩
      rcases mem_listSet he with rfl | hmem
      · exact Option.some.inj hEq ▸ minUtilAgentList_le _ _ _ _
      · exact hinv.2 e hmem i hEq
  · intro x _ assign _ hinv
    exact length_encAlloc_le (le_of_eq hinv.1) hinv.2

private theorem phase3OrderList_polyTime :
    ComputableInPolyTime
      (fun x : IntegralInstance =>
        phase3OrderList x.1 x.2.2.1 (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2)
          (phase2List x.1 x.2.1 x.2.2.1 x.2.2.2))
      encIntegralInstance (encList encUnary) := by
  unfold phase3OrderList
  refine ComputableInPolyTime.mergeSortWithInput
    (r := fun (x : IntegralInstance) (i j : ℕ) =>
      agentUtilList x.2.2.1 (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2)
          (phase2List x.1 x.2.1 x.2.2.1 x.2.2.2) i ≤
        agentUtilList x.2.2.1 (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2)
          (phase2List x.1 x.2.1 x.2.2.1 x.2.2.2) j)
    (ComputableInPolyTime.range.comp inst_n_pt) ?_
    (fun _ _ _ _ h1 h2 => h1.trans h2) (fun _ a b => Nat.le_total _ _)
  let EC := encCapturedComparison encIntegralInstance encUnary
  have c1 : ComputableInPolyTime (fun q : (IntegralInstance × ℕ) × ℕ => q.1)
      EC (encPair encIntegralInstance encUnary) := ComputableInPolyTime.fst _ _
  have c_x : ComputableInPolyTime (fun q : (IntegralInstance × ℕ) × ℕ => q.1.1)
      EC encIntegralInstance := c1.fst'
  have c_i : ComputableInPolyTime (fun q : (IntegralInstance × ℕ) × ℕ => q.1.2)
      EC encUnary := c1.snd'
  have c_j : ComputableInPolyTime (fun q : (IntegralInstance × ℕ) × ℕ => q.2)
      EC encUnary := ComputableInPolyTime.snd _ _
  exact ComputableInPolyTime.binary_le'
    (agentUtilList_polyTime (inst_p_pt.comp c_x) (effHeavyMatrix_polyTime.comp c_x)
      (phase2List_polyTime.comp c_x) c_i)
    (agentUtilList_polyTime (inst_p_pt.comp c_x) (effHeavyMatrix_polyTime.comp c_x)
      (phase2List_polyTime.comp c_x) c_j)

private abbrev P3Par := ((ℕ × ℕ) × (ℕ × List (List Bool))) × List ℕ
private abbrev encP3Par : P3Par ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encPair encNat encHeavyMatrix)) (encList encUnary)

private abbrev encP3State : (P3Par × List (Option ℕ)) ↪ List Bool :=
  encPair encP3Par encAlloc

private theorem p3_par_pt :
    ComputableInPolyTime (fun q : P3Par × List (Option ℕ) => q.1) encP3State encP3Par :=
  ComputableInPolyTime.fst _ _

private theorem p3_ass_pt :
    ComputableInPolyTime (fun q : P3Par × List (Option ℕ) => q.2) encP3State encAlloc :=
  ComputableInPolyTime.snd _ _

private theorem p3_n_pt :
    ComputableInPolyTime (fun q : P3Par × List (Option ℕ) => q.1.1.1.1) encP3State encUnary :=
  p3_par_pt.fst'.fst'.fst'

private theorem p3_m_pt :
    ComputableInPolyTime (fun q : P3Par × List (Option ℕ) => q.1.1.1.2) encP3State encUnary :=
  p3_par_pt.fst'.fst'.snd'

private theorem p3_p_pt :
    ComputableInPolyTime (fun q : P3Par × List (Option ℕ) => q.1.1.2.1) encP3State encNat :=
  p3_par_pt.fst'.snd'.fst'

private theorem p3_h_pt :
    ComputableInPolyTime (fun q : P3Par × List (Option ℕ) => q.1.1.2.2)
      encP3State encHeavyMatrix :=
  p3_par_pt.fst'.snd'.snd'

private theorem p3_ord_pt :
    ComputableInPolyTime (fun q : P3Par × List (Option ℕ) => q.1.2)
      encP3State (encList encUnary) :=
  p3_par_pt.snd'

private theorem maxMinIdxList_polyTime :
    ComputableInPolyTime
      (fun q : P3Par × List (Option ℕ) =>
        maxMinIdxList q.1.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      encP3State encUnary := by
  unfold maxMinIdxList
  have hrev :
      ComputableInPolyTime (fun q : P3Par × List (Option ℕ) => (List.range q.1.1.1.1).reverse)
        encP3State (encList encUnary) :=
    ComputableInPolyTime.listReverseWithInput (ComputableInPolyTime.range.comp p3_n_pt)
  refine ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.findWithInput hrev ?_) (ComputableInPolyTime.const 0)
  have f1 : ComputableInPolyTime (fun r : (P3Par × List (Option ℕ)) × ℕ => r.1)
      (encPair encP3State encUnary) encP3State := ComputableInPolyTime.fst _ _
  have f2 : ComputableInPolyTime (fun r : (P3Par × List (Option ℕ)) × ℕ => r.2)
      (encPair encP3State encUnary) encUnary := ComputableInPolyTime.snd _ _
  have hu : ComputableInPolyTime
      (fun r : (P3Par × List (Option ℕ)) × ℕ =>
        agentUtilList r.1.1.1.2.1 r.1.1.1.2.2 r.1.2 (r.1.1.2.getD r.2 0))
      (encPair encP3State encUnary) encNat :=
    agentUtilList_polyTime (p3_p_pt.comp f1) (p3_h_pt.comp f1) (p3_ass_pt.comp f1)
      (ComputableInPolyTime.listGetDWithInput (p3_ord_pt.comp f1) f2 0)
  have hu0 : ComputableInPolyTime
      (fun r : (P3Par × List (Option ℕ)) × ℕ =>
        agentUtilList r.1.1.1.2.1 r.1.1.1.2.2 r.1.2 (r.1.1.2.getD 0 0))
      (encPair encP3State encUnary) encNat :=
    agentUtilList_polyTime (p3_p_pt.comp f1) (p3_h_pt.comp f1) (p3_ass_pt.comp f1)
      (ComputableInPolyTime.listGetDWithInput (p3_ord_pt.comp f1) (ComputableInPolyTime.const 0) 0)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.binary_le' hu hu0) (ComputableInPolyTime.binary_le' hu0 hu)

private theorem minMaxIdxList_polyTime :
    ComputableInPolyTime
      (fun q : P3Par × List (Option ℕ) =>
        minMaxIdxList q.1.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      encP3State encUnary := by
  unfold minMaxIdxList
  have hn1 : ComputableInPolyTime (fun q : P3Par × List (Option ℕ) => q.1.1.1.1 - 1)
      encP3State encUnary :=
    ComputableInPolyTime.unary_sub' p3_n_pt (ComputableInPolyTime.const 1)
  refine ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp p3_n_pt) ?_) hn1
  have f1 : ComputableInPolyTime (fun r : (P3Par × List (Option ℕ)) × ℕ => r.1)
      (encPair encP3State encUnary) encP3State := ComputableInPolyTime.fst _ _
  have f2 : ComputableInPolyTime (fun r : (P3Par × List (Option ℕ)) × ℕ => r.2)
      (encPair encP3State encUnary) encUnary := ComputableInPolyTime.snd _ _
  have hu : ComputableInPolyTime
      (fun r : (P3Par × List (Option ℕ)) × ℕ =>
        agentUtilList r.1.1.1.2.1 r.1.1.1.2.2 r.1.2 (r.1.1.2.getD r.2 0))
      (encPair encP3State encUnary) encNat :=
    agentUtilList_polyTime (p3_p_pt.comp f1) (p3_h_pt.comp f1) (p3_ass_pt.comp f1)
      (ComputableInPolyTime.listGetDWithInput (p3_ord_pt.comp f1) f2 0)
  have huM : ComputableInPolyTime
      (fun r : (P3Par × List (Option ℕ)) × ℕ =>
        agentUtilList r.1.1.1.2.1 r.1.1.1.2.2 r.1.2 (r.1.1.2.getD (r.1.1.1.1.1 - 1) 0))
      (encPair encP3State encUnary) encNat :=
    agentUtilList_polyTime (p3_p_pt.comp f1) (p3_h_pt.comp f1) (p3_ass_pt.comp f1)
      (ComputableInPolyTime.listGetDWithInput (p3_ord_pt.comp f1) (hn1.comp f1) 0)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.binary_le' hu huM) (ComputableInPolyTime.binary_le' huM hu)

private theorem phase3StepList_polyTime :
    ComputableInPolyTime
      (fun q : P3Par × List (Option ℕ) =>
        phase3StepList q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      encP3State encAlloc := by
  unfold phase3StepList
  have hu0 : ComputableInPolyTime
      (fun q : P3Par × List (Option ℕ) =>
        agentUtilList q.1.1.2.1 q.1.1.2.2 q.2 (q.1.2.getD 0 0)) encP3State encNat :=
    agentUtilList_polyTime p3_p_pt p3_h_pt p3_ass_pt
      (ComputableInPolyTime.listGetDWithInput p3_ord_pt (ComputableInPolyTime.const 0) 0)
  have huM : ComputableInPolyTime
      (fun q : P3Par × List (Option ℕ) =>
        agentUtilList q.1.1.2.1 q.1.1.2.2 q.2 (q.1.2.getD (q.1.1.1.1 - 1) 0)) encP3State encNat :=
    agentUtilList_polyTime p3_p_pt p3_h_pt p3_ass_pt
      (ComputableInPolyTime.listGetDWithInput p3_ord_pt
        (ComputableInPolyTime.unary_sub' p3_n_pt (ComputableInPolyTime.const 1)) 0)
  have hcond : ComputableInPolyTime
      (fun q : P3Par × List (Option ℕ) =>
        decide (q.1.1.2.1 * agentUtilList q.1.1.2.1 q.1.1.2.2 q.2 (q.1.2.getD 0 0) + q.1.1.2.1 <
          agentUtilList q.1.1.2.1 q.1.1.2.2 q.2 (q.1.2.getD (q.1.1.1.1 - 1) 0)))
      encP3State encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' p3_p_pt hu0) p3_p_pt) huM
  refine ComputableInPolyTime.ite_decide hcond ?_ p3_ass_pt
  have hkA : ComputableInPolyTime
      (fun q : P3Par × List (Option ℕ) =>
        q.1.2.getD (maxMinIdxList q.1.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) 0) encP3State encUnary :=
    ComputableInPolyTime.listGetDWithInput p3_ord_pt maxMinIdxList_polyTime 0
  have htA : ComputableInPolyTime
      (fun q : P3Par × List (Option ℕ) =>
        q.1.2.getD (minMaxIdxList q.1.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) 0) encP3State encUnary :=
    ComputableInPolyTime.listGetDWithInput p3_ord_pt minMaxIdxList_polyTime 0
  have hfindG : ComputableInPolyTime
      (fun q : P3Par × List (Option ℕ) =>
        (List.range q.1.1.1.2).find? fun g =>
          q.2.getD g none ==
            some (q.1.2.getD (minMaxIdxList q.1.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) 0))
      encP3State (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp p3_m_pt) ?_
    have f1 : ComputableInPolyTime (fun r : (P3Par × List (Option ℕ)) × ℕ => r.1)
        (encPair encP3State encUnary) encP3State := ComputableInPolyTime.fst _ _
    have f2 : ComputableInPolyTime (fun r : (P3Par × List (Option ℕ)) × ℕ => r.2)
        (encPair encP3State encUnary) encUnary := ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.beq
      (ComputableInPolyTime.listGetDWithInput (p3_ass_pt.comp f1) f2 none)
      ((ComputableInPolyTime.optionSome encUnary).comp (htA.comp f1))
  refine ComputableInPolyTime.optionElimWithInput hfindG p3_ass_pt ?_
  have f1 : ComputableInPolyTime (fun r : (P3Par × List (Option ℕ)) × ℕ => r.1)
      (encPair encP3State encUnary) encP3State := ComputableInPolyTime.fst _ _
  have f2 : ComputableInPolyTime (fun r : (P3Par × List (Option ℕ)) × ℕ => r.2)
      (encPair encP3State encUnary) encUnary := ComputableInPolyTime.snd _ _
  exact listSet_polyTime (p3_ass_pt.comp f1) f2
    ((ComputableInPolyTime.optionSome encUnary).comp (hkA.comp f1))

/-- **Polynomial-Time Certificate (Algorithm 2)**: `twoValueMaxNSWList` is computable in
polynomial time on a multi-tape Turing machine (`ComputableInPolyTime`). -/
theorem twoValueMaxNSWList_polyTime :
    ComputableInPolyTime twoValueMaxNSWList encIntegralInstance encAlloc := by
  unfold twoValueMaxNSWList
  have hpar : ComputableInPolyTime
      (fun x : IntegralInstance =>
        (((x.1, x.2.1), (x.2.2.1, effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2)),
          phase3OrderList x.1 x.2.2.1 (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2)
            (phase2List x.1 x.2.1 x.2.2.1 x.2.2.2)))
      encIntegralInstance encP3Par :=
    ((inst_n_pt.prod inst_m_pt).prod (inst_p_pt.prod effHeavyMatrix_polyTime)).prod
      phase3OrderList_polyTime
  let inv : IntegralInstance → ℕ → List (Option ℕ) → Prop :=
    fun x _ assign =>
      assign.length = x.2.1 ∧ ∀ e ∈ assign, ∀ i : ℕ, e = some i → i ≤ x.1
  have hsize : PolyBounded (fun x : IntegralInstance => (encIntegralInstance x).length)
      (fun x => x.2.1 * (2 * (x.1 + 1) + 1)) := by
    have hn : PolyBounded (fun x : IntegralInstance => (encIntegralInstance x).length)
        (fun x => x.1) :=
      PolyBounded.self.mono fun x => by
        have h := length_le_encPair_left encUnary
          (encPair encUnary (encPair encNat encHeavyMatrix)) x
        simpa only [encUnary_apply, List.length_replicate] using h
    have hm : PolyBounded (fun x : IntegralInstance => (encIntegralInstance x).length)
        (fun x => x.2.1) :=
      PolyBounded.self.mono fun x => by
        have h1 := length_le_encPair_right encUnary
          (encPair encUnary (encPair encNat encHeavyMatrix)) x
        have h2 := length_le_encPair_left encUnary (encPair encNat encHeavyMatrix) x.2
        simp only [encUnary_apply, List.length_replicate] at h2
        exact h2.trans h1
    exact hm.mul (((PolyBounded.const 2).mul (hn.add (PolyBounded.const 1))).add
      (PolyBounded.const 1))
  refine (ComputableInPolyTime.iterateWith_spec
    (par := fun x : IntegralInstance =>
      (((x.1, x.2.1), (x.2.2.1, effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2)),
        phase3OrderList x.1 x.2.2.1 (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2)
          (phase2List x.1 x.2.1 x.2.2.1 x.2.2.2)))
    (count := fun x => x.2.1)
    (init := fun x => phase2List x.1 x.2.1 x.2.2.1 x.2.2.2)
    (step := fun q assign => phase3StepList q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2 assign)
    hpar inst_m_pt phase2List_polyTime phase3StepList_polyTime inv ?_ ?_ hsize ?_).1
  · intro x
    -- Base: `phase2List` preserves `length = m` and `i ≤ n`.
    have hbase : ∀ (gs : List ℕ) (assign : List (Option ℕ)),
        (assign.length = x.2.1 ∧ ∀ e ∈ assign, ∀ i : ℕ, e = some i → i ≤ x.1) →
        let b := gs.foldl (phase2StepList x.1 x.2.2.1 (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2))
          assign
        b.length = x.2.1 ∧ ∀ e ∈ b, ∀ i : ℕ, e = some i → i ≤ x.1 := by
      intro gs
      induction gs with
      | nil => intro assign h; exact h
      | cons g rest ih =>
        intro assign h
        simp only [List.foldl_cons]
        refine ih _ ?_
        unfold phase2StepList
        split_ifs
        · exact h
        · refine ⟨by rw [listSet_length, h.1], fun e he i hEq => ?_⟩
          rcases mem_listSet he with rfl | hmem
          · exact Option.some.inj hEq ▸ minUtilAgentList_le _ _ _ _
          · exact h.2 e hmem i hEq
    have hiff2 : ∀ (i : Fin x.1) (g : Fin x.2.1),
        (decodeIntegralValuation x.1 x.2.1 2
          (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2)).weight i g = (2 : ℤ) ↔
        heavyEdge (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2) i.1 g.1 = true := by
      intro i g; rw [decodeIntegralValuation_weight]
      cases heavyEdge (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2) i.1 g.1 <;> simp
    have hv1 := (binaryMaxNSWList_spec hiff2).1
    exact hbase (List.range x.2.1) _ ⟨hv1.1, fun e he i hEq => Nat.le_of_lt (hv1.2 e he i hEq)⟩
  · intro x _ assign _ hinv
    set ord := phase3OrderList x.1 x.2.2.1 (effHeavyMatrix x.1 x.2.1 x.2.2.1 x.2.2.2)
      (phase2List x.1 x.2.1 x.2.2.1 x.2.2.2)
    have hperm : ord.Perm (List.range x.1) := List.mergeSort_perm _ _
    have hord_le : ∀ idx : ℕ, ord.getD idx 0 ≤ x.1 := by
      intro idx
      by_cases hlt : idx < ord.length
      · rw [List.getD_eq_getElem _ _ hlt]
        exact Nat.le_of_lt (List.mem_range.1 (hperm.subset (List.getElem_mem hlt)))
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
        exact Nat.zero_le _
    unfold phase3StepList
    dsimp only
    split_ifs
    · cases hf : (List.range x.2.1).find? _ with
      | none => exact hinv
      | some g =>
        simp only [Option.elim_some]
        refine ⟨by rw [listSet_length, hinv.1], fun e he i hEq => ?_⟩
        rcases mem_listSet he with rfl | hmem
        · exact Option.some.inj hEq ▸ hord_le _
        · exact hinv.2 e hmem i hEq
    · exact hinv
  · intro x _ assign _ hinv
    exact length_encAlloc_le (le_of_eq hinv.1) hinv.2

/-! ### Correctness of List-Level Algorithm 2 and Theorem 10 -/

private theorem phase2List_spec {n m p : ℕ} {heavy : List (List Bool)}
    (hn : 0 < n) :
    let eff := effHeavyMatrix n m p heavy
    let W := decodeIntegralValuation n m p eff
    let a2 := phase2List n m p heavy
    ValidAssign n m a2 ∧
    (decodeAlloc n m a2).IsComplete ∧
    heavyPart W (p : ℤ) (decodeAlloc n m a2) = decodeAlloc n m (binaryMaxNSWList n m eff) ∧
    (∀ i : Fin n, (lightBundle W (p : ℤ) (decodeAlloc n m a2) i).Nonempty →
      W.bundleVal i ((decodeAlloc n m a2).bundle i) ≤
        minUtility W (decodeAlloc n m a2) hn + 1) := by
  set eff := effHeavyMatrix n m p heavy
  set W := decodeIntegralValuation n m p eff
  have hiff : ∀ (i : Fin n) (g : Fin m), W.weight i g = (p : ℤ) ↔ heavyEdge eff i.1 g.1 = true :=
    effHeavyMatrix_iff
  have h2v := decodeIntegralValuation_isTwoValue n m p eff
  obtain ⟨hv1, _, hH1, hall1, _, _⟩ := binaryMaxNSWList_spec hiff
  have hstep : ∀ (gs : List ℕ) (assign : List (Option ℕ)),
      (∀ g ∈ gs, g < m) →
      ValidAssign n m assign →
      heavyPart W (p : ℤ) (decodeAlloc n m assign) = decodeAlloc n m (binaryMaxNSWList n m eff) →
      (∀ i : Fin n, (lightBundle W (p : ℤ) (decodeAlloc n m assign) i).Nonempty →
        W.bundleVal i ((decodeAlloc n m assign).bundle i) ≤
          minUtility W (decodeAlloc n m assign) hn + 1) →
      let b := gs.foldl (phase2StepList n p eff) assign
      ValidAssign n m b ∧
      heavyPart W (p : ℤ) (decodeAlloc n m b) = decodeAlloc n m (binaryMaxNSWList n m eff) ∧
      (∀ g ∈ gs, (b.getD g none).isSome = true) ∧
      (∀ g < m, (assign.getD g none).isSome = true → (b.getD g none).isSome = true) ∧
      (∀ i : Fin n, (lightBundle W (p : ℤ) (decodeAlloc n m b) i).Nonempty →
        W.bundleVal i ((decodeAlloc n m b).bundle i) ≤
          minUtility W (decodeAlloc n m b) hn + 1) := by
    intro gs
    induction gs with
    | nil =>
      intro assign _ hv hH hwf
      exact ⟨hv, hH, fun _ h => by simp at h, fun _ _ h => h, hwf⟩
    | cons g rest ih =>
      intro assign hgs hv hH hwf
      simp only [List.foldl_cons]
      have hgm : g < m := hgs g List.mem_cons_self
      have h1 : ValidAssign n m (phase2StepList n p eff assign g) ∧
          heavyPart W (p : ℤ) (decodeAlloc n m (phase2StepList n p eff assign g)) =
            decodeAlloc n m (binaryMaxNSWList n m eff) ∧
          ((phase2StepList n p eff assign g).getD g none).isSome = true ∧
          (∀ x < m, (assign.getD x none).isSome = true →
            ((phase2StepList n p eff assign g).getD x none).isSome = true) ∧
          (∀ i : Fin n,
            (lightBundle W (p : ℤ) (decodeAlloc n m (phase2StepList n p eff assign g)) i).Nonempty →
            W.bundleVal i ((decodeAlloc n m (phase2StepList n p eff assign g)).bundle i) ≤
              minUtility W (decodeAlloc n m (phase2StepList n p eff assign g)) hn + 1) := by
        unfold phase2StepList
        cases hget : assign.getD g none with
        | some j =>
          simp only [Option.isSome_some, ↓reduceIte]
          exact ⟨hv, hH, by rw [hget]; rfl, fun _ _ h => h, hwf⟩
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hk, hk_min⟩ := minUtilAgentList_spec hn hv hiff
          set k := minUtilAgentList n p eff assign
          set kf : Fin n := ⟨k, hk⟩
          set gf : Fin m := ⟨g, hgm⟩
          have hv' : ValidAssign n m (listSet assign g (some k)) := validAssign_listSet hv hk
          have hdec : decodeAlloc n m (listSet assign g (some k)) =
              (decodeAlloc n m assign).giveGood kf gf
                (by
                  rw [mem_decodeAlloc_allocatedGoods]
                  rintro ⟨i, hi⟩
                  rw [hget] at hi; simp at hi) :=
            decodeAlloc_listSet_of_none (g := gf) (u := kf) hv hget
          have hg_not_alloc : gf ∉ (decodeAlloc n m assign).allocatedGoods := by
            rw [mem_decodeAlloc_allocatedGoods]
            rintro ⟨i, hi⟩; rw [hget] at hi; simp at hi
          have hg_light_all : ∀ i : Fin n, W.weight i gf ≠ (p : ℤ) := fun i hi =>
            hg_not_alloc (by
              have hgP1 := hall1 gf ⟨i, hi⟩
              rw [← hH] at hgP1
              obtain ⟨j, hj⟩ := BundleAllocation.mem_allocatedGoods.1 hgP1
              exact BundleAllocation.mem_allocatedGoods.2 ⟨j, (mem_heavyPart_bundle.1 hj).1⟩)
          have hwg1 : W.weight kf gf = 1 :=
            (isTwoValueValuation_iff.1 h2v kf gf).resolve_right (hg_light_all kf)
          have hH' : heavyPart W (p : ℤ) (decodeAlloc n m (listSet assign g (some k))) =
              decodeAlloc n m (binaryMaxNSWList n m eff) := by
            rw [hdec, ← hH]; ext i x; simp only [mem_heavyPart_bundle]
            by_cases hik : i = kf
            · subst i
              rw [BundleAllocation.giveGood_bundle_self, Finset.mem_insert]
              exact ⟨fun ⟨hx, hw⟩ => ⟨hx.resolve_left (fun h => hg_light_all kf (h ▸ hw)), hw⟩,
                fun ⟨hx, hw⟩ => ⟨Or.inr hx, hw⟩⟩
            · rw [BundleAllocation.giveGood_bundle_of_ne _ gf hg_not_alloc hik]
          have hg_some : ((listSet assign g (some k)).getD g none).isSome = true := by
            rw [listSet_getD_eq assign g (some k) none (hv.1 ▸ hgm)]; rfl
          have hdom : ∀ x < m, (assign.getD x none).isSome = true →
              ((listSet assign g (some k)).getD x none).isSome = true := by
            intro x _ hx
            by_cases hxg : x = g
            · subst x; exact hg_some
            · rw [listSet_getD_ne assign g x (some k) none hxg]; exact hx
          have hmin_mono : minUtility W (decodeAlloc n m assign) hn ≤
              minUtility W (decodeAlloc n m (listSet assign g (some k))) hn := by
            rw [hdec]
            obtain ⟨i, hi⟩ := exists_eq_minUtility W ((decodeAlloc n m assign).giveGood kf gf
              hg_not_alloc) hn
            rw [← hi]
            by_cases hik : i = kf
            · subst i
              have hgk : gf ∉ (decodeAlloc n m assign).bundle kf := fun h =>
                hg_not_alloc (BundleAllocation.mem_allocatedGoods.2 ⟨kf, h⟩)
              rw [BundleAllocation.giveGood_bundle_self, W.bundleVal_insert hgk, hwg1]
              have := minUtility_le W (decodeAlloc n m assign) hn kf; linarith
            · rw [BundleAllocation.giveGood_bundle_of_ne _ gf hg_not_alloc hik]
              exact minUtility_le W (decodeAlloc n m assign) hn i
          have hwf' : ∀ i : Fin n,
              (lightBundle W (p : ℤ) (decodeAlloc n m (listSet assign g (some k))) i).Nonempty →
              W.bundleVal i ((decodeAlloc n m (listSet assign g (some k))).bundle i) ≤
                minUtility W (decodeAlloc n m (listSet assign g (some k))) hn + 1 := by
            intro i hi
            rw [hdec] at hi ⊢
            by_cases hik : i = kf
            · subst i
              have hgk : gf ∉ (decodeAlloc n m assign).bundle kf := fun h =>
                hg_not_alloc (BundleAllocation.mem_allocatedGoods.2 ⟨kf, h⟩)
              rw [BundleAllocation.giveGood_bundle_self, W.bundleVal_insert hgk, hwg1, hk_min]
              rw [hdec] at hmin_mono; linarith
            · have hb : ((decodeAlloc n m assign).giveGood kf gf hg_not_alloc).bundle i =
                  (decodeAlloc n m assign).bundle i :=
                BundleAllocation.giveGood_bundle_of_ne _ gf hg_not_alloc hik
              have hl : lightBundle W (p : ℤ)
                  ((decodeAlloc n m assign).giveGood kf gf hg_not_alloc) i =
                  lightBundle W (p : ℤ) (decodeAlloc n m assign) i := by
                ext x; simp [mem_lightBundle, hb]
              rw [hb]; rw [hdec] at hmin_mono
              exact (hwf i (hl ▸ hi)).trans (by linarith)
          exact ⟨hv', hH', hg_some, hdom, hwf'⟩
      obtain ⟨hv1', hH1', hg1', hdom1', hwf1'⟩ := h1
      obtain ⟨hv2, hH2, hrest2, hdom2, hwf2⟩ :=
        ih (phase2StepList n p eff assign g)
          (fun x hx => hgs x (List.mem_cons_of_mem g hx)) hv1' hH1' hwf1'
      refine ⟨hv2, hH2, fun x hx => ?_, fun x hx hxs => hdom2 x hx (hdom1' x hx hxs), hwf2⟩
      rcases List.mem_cons.1 hx with hxg | hx'
      · rw [hxg]; exact hdom2 g hgm hg1'
      · exact hrest2 x hx'
  have hP1wf : ∀ i : Fin n,
      (lightBundle W (p : ℤ) (decodeAlloc n m (binaryMaxNSWList n m eff)) i).Nonempty →
      W.bundleVal i ((decodeAlloc n m (binaryMaxNSWList n m eff)).bundle i) ≤
        minUtility W (decodeAlloc n m (binaryMaxNSWList n m eff)) hn + 1 := by
    intro i ⟨g, hg⟩
    exact absurd (lightBundle_eq_empty_of_isHeavyOnly hH1 i ▸ hg) (Finset.notMem_empty g)
  obtain ⟨hv2, hH2, hall2, _, hwf2⟩ :=
    hstep (List.range m) (binaryMaxNSWList n m eff) (fun _ h => List.mem_range.1 h)
      hv1 (heavyPart_eq_self hH1) hP1wf
  refine ⟨hv2, (decodeAlloc_isComplete_iff hv2).2 fun g hg => hall2 g (List.mem_range.2 hg),
    hH2, hwf2⟩

/-- **Exact Optimality of List-Level Algorithm 2**: For every well-formed integral 2-value
instance `inst = (n, m, p, heavy)`, `decodeAlloc n m (twoValueMaxNSWList inst)` maximizes Nash
social welfare (`IsMaxNashWelfare`). -/
theorem twoValueMaxNSWList_isMaxNashWelfare {n m p : ℕ} {heavy : List (List Bool)}
    (hwf : WellFormedIntegralInstance (n, m, p, heavy)) :
    ValidAssign n m (twoValueMaxNSWList (n, m, p, heavy)) ∧
    (decodeIntegralValuation n m p heavy).IsMaxNashWelfare
      (decodeAlloc n m (twoValueMaxNSWList (n, m, p, heavy))) := by
  obtain ⟨hn, hp, _, _⟩ := wellFormedIntegralInstance_iff n m p heavy |>.1 hwf
  set eff := effHeavyMatrix n m p heavy
  set W := decodeIntegralValuation n m p eff
  have hWeq : W = decodeIntegralValuation n m p heavy := effHeavyMatrix_decode hp
  have hiff : ∀ (i : Fin n) (g : Fin m), W.weight i g = (p : ℤ) ↔ heavyEdge eff i.1 g.1 = true :=
    effHeavyMatrix_iff
  have h2v := decodeIntegralValuation_isTwoValue n m p eff
  have hpZ : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  obtain ⟨_, _, _, hall1, _, hlex1⟩ := binaryMaxNSWList_spec hiff
  obtain ⟨hv2, hcomp2, hH2, hwf2⟩ := phase2List_spec (heavy := heavy) hn
  set a2 := phase2List n m p heavy
  set ord := phase3OrderList n p eff a2
  -- Build permutation `σ : Equiv.Perm (Fin n)` from `ord`!
  have hperm : ord.Perm (List.range n) := List.mergeSort_perm _ _
  have hord_len : ord.length = n := hperm.length_eq.trans List.length_range
  have hord_nodup : ord.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hord_lt : ∀ idx : Fin n, ord[idx.1]'(by rw [hord_len]; exact idx.2) < n := fun idx =>
    List.mem_range.1 (hperm.subset (List.getElem_mem (by rw [hord_len]; exact idx.2)))
  let f : Fin n → Fin n := fun idx => ⟨ord[idx.1]'(by rw [hord_len]; exact idx.2), hord_lt idx⟩
  have hfinj : Function.Injective f := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hord_nodup).1 (congrArg Fin.val hij))
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  have hσ_getD (idx : Fin n) : ord.getD idx.1 0 = (σ idx).1 := by
    rw [List.getD_eq_getElem _ _ (by rw [hord_len]; exact idx.2)]; rfl
  -- Monotonicity of `a2` along `σ` via `List.pairwise_mergeSort`.
  have hpw : ord.Pairwise fun a b =>
      decide (agentUtilList p eff a2 a ≤ agentUtilList p eff a2 b) = true :=
    List.pairwise_mergeSort (le := fun a b =>
      decide (agentUtilList p eff a2 a ≤ agentUtilList p eff a2 b))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (by
        intro a b
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact Nat.le_total _ _)
      (List.range n)
  have hmono2 : Monotone fun idx : Fin n =>
      W.bundleVal (σ idx) ((decodeAlloc n m a2).bundle (σ idx)) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hrel := List.pairwise_iff_getElem.1 hpw i.1 j.1
        (by rw [hord_len]; exact i.2) (by rw [hord_len]; exact j.2) hlt
      simp only [decide_eq_true_eq] at hrel
      have h1 := agentUtilList_eq_bundleVal hv2 hiff (σ i)
      have h2 := agentUtilList_eq_bundleVal hv2 hiff (σ j)
      change ((agentUtilList p eff a2 (ord[i.1]'(by rw [hord_len]; exact i.2)) : ℕ) : ℤ) = _ at h1
      change ((agentUtilList p eff a2 (ord[j.1]'(by rw [hord_len]; exact j.2)) : ℕ) : ℤ) = _ at h2
      dsimp only [W]
      omega
  -- Sequence of Phase 3 list states.
  set lseq : ℕ → List (Option ℕ) := fun r => (phase3StepList n m p eff ord)^[r] a2
  set seq : ℕ → BundleAllocation n m := fun r => decodeAlloc n m (lseq r)
  have hstep_valid : ∀ assign : List (Option ℕ), ValidAssign n m assign →
      ValidAssign n m (phase3StepList n m p eff ord assign) ∧
        IsPhase3Step W (p : ℤ) hn σ (decodeAlloc n m assign)
          (decodeAlloc n m (phase3StepList n m p eff ord assign)) := by
    intro assign hv
    set A := decodeAlloc n m assign
    have hu0 : ((agentUtilList p eff assign (ord.getD 0 0) : ℕ) : ℤ) =
        W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) := by
      rw [hσ_getD ⟨0, hn⟩]; exact agentUtilList_eq_bundleVal hv hiff (σ ⟨0, hn⟩)
    have hn1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    have huM : ((agentUtilList p eff assign (ord.getD (n - 1) 0) : ℕ) : ℤ) =
        W.bundleVal (σ ⟨n - 1, hn1⟩) (A.bundle (σ ⟨n - 1, hn1⟩)) := by
      rw [hσ_getD ⟨n - 1, hn1⟩]; exact agentUtilList_eq_bundleVal hv hiff (σ ⟨n - 1, hn1⟩)
    have hcond_iff :
        (p * agentUtilList p eff assign (ord.getD 0 0) + p <
          agentUtilList p eff assign (ord.getD (n - 1) 0)) ↔
        ((p : ℤ) * W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) + (p : ℤ) <
          W.bundleVal (σ ⟨n - 1, hn1⟩) (A.bundle (σ ⟨n - 1, hn1⟩))) := by
      rw [← hu0, ← huM]; norm_cast
    -- Characterize `maxMinIdxList` and `minMaxIdxList`.
    have hk_eq : maxMinIdxList n p eff ord assign = (maxMinIdx W hn σ A).1 := by
      set u0N := agentUtilList p eff assign (ord.getD 0 0)
      have hpred_iff (idx : Fin n) :
          (decide (agentUtilList p eff assign (ord.getD idx.1 0) ≤ u0N) &&
            decide (u0N ≤ agentUtilList p eff assign (ord.getD idx.1 0))) = true ↔
          W.bundleVal (σ idx) (A.bundle (σ idx)) =
            W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [hσ_getD idx, ← agentUtilList_eq_bundleVal hv hiff (σ idx), ← hu0]
        omega
      have hne : ((List.range n).reverse.find? fun idx =>
          let u := agentUtilList p eff assign (ord.getD idx 0)
          decide (u ≤ u0N) && decide (u0N ≤ u)) ≠ none := by
        intro hnone
        have h1 := List.find?_eq_none.1 hnone 0 (List.mem_reverse.2 (List.mem_range.2 hn))
        have h2 := (hpred_iff ⟨0, hn⟩).2 rfl
        rw [h2] at h1; exact h1 rfl
      cases hf : (List.range n).reverse.find? (fun idx =>
          let u := agentUtilList p eff assign (ord.getD idx 0)
          decide (u ≤ u0N) && decide (u0N ≤ u)) with
      | none => exact absurd hf hne
      | some k =>
        have hk : k < n := List.mem_range.1 (List.mem_reverse.1 (List.mem_of_find?_eq_some hf))
        have hfsome := List.find?_some hf
        have hval_k := (hpred_iff ⟨k, hk⟩).1 hfsome
        have hle1 : (⟨k, hk⟩ : Fin n) ≤ maxMinIdx W hn σ A :=
          (maxMinIdx_spec W hn σ A).2 ⟨k, hk⟩ hval_k
        have hle2 : maxMinIdx W hn σ A ≤ ⟨k, hk⟩ := by
          by_contra hlt
          have hgt : k < (maxMinIdx W hn σ A).1 := Fin.lt_def.1 (lt_of_not_ge hlt)
          obtain ⟨_, l1, l2, hsplit, hnone1⟩ := List.find?_eq_some_iff_append.1 hf
          have hmem : (maxMinIdx W hn σ A).1 ∈ l1 ++ k :: l2 :=
            hsplit ▸ List.mem_reverse.2 (List.mem_range.2 (maxMinIdx W hn σ A).2)
          rcases List.mem_append.1 hmem with h1 | h2
          · have hf1 := hnone1 _ h1
            have ht1 := (hpred_iff (maxMinIdx W hn σ A)).2 (maxMinIdx_spec W hn σ A).1
            rw [ht1] at hf1; exact Bool.noConfusion hf1
          · rcases List.mem_cons.1 h2 with hEq | h2'
            · omega
            · have hpwR : (List.range n).reverse.Pairwise (· > ·) :=
                List.pairwise_reverse.2 List.pairwise_lt_range
              rw [hsplit] at hpwR
              have hlt' := (List.pairwise_cons.1 (List.pairwise_append.1 hpwR).2.1).1 _ h2'
              omega
        have hEq : (⟨k, hk⟩ : Fin n) = maxMinIdx W hn σ A := le_antisymm hle1 hle2
        dsimp only [maxMinIdxList]
        rw [hf]
        exact congrArg Fin.val hEq
    have ht_eq : minMaxIdxList n p eff ord assign = (minMaxIdx W hn σ A).1 := by
      set uMN := agentUtilList p eff assign (ord.getD (n - 1) 0)
      have hpred_iff (idx : Fin n) :
          (decide (agentUtilList p eff assign (ord.getD idx.1 0) ≤ uMN) &&
            decide (uMN ≤ agentUtilList p eff assign (ord.getD idx.1 0))) = true ↔
          W.bundleVal (σ idx) (A.bundle (σ idx)) =
            W.bundleVal (σ ⟨n - 1, hn1⟩) (A.bundle (σ ⟨n - 1, hn1⟩)) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [hσ_getD idx, ← agentUtilList_eq_bundleVal hv hiff (σ idx), ← huM]
        omega
      have hne : ((List.range n).find? fun idx =>
          let u := agentUtilList p eff assign (ord.getD idx 0)
          decide (u ≤ uMN) && decide (uMN ≤ u)) ≠ none := by
        intro hnone
        have h1 := List.find?_eq_none.1 hnone (n - 1) (List.mem_range.2 hn1)
        have h2 := (hpred_iff ⟨n - 1, hn1⟩).2 rfl
        rw [h2] at h1; exact h1 rfl
      cases hf : (List.range n).find? (fun idx =>
          let u := agentUtilList p eff assign (ord.getD idx 0)
          decide (u ≤ uMN) && decide (uMN ≤ u)) with
      | none => exact absurd hf hne
      | some t =>
        have ht : t < n := List.mem_range.1 (List.mem_of_find?_eq_some hf)
        have hfsome := List.find?_some hf
        have hval_t := (hpred_iff ⟨t, ht⟩).1 hfsome
        have hle1 : minMaxIdx W hn σ A ≤ ⟨t, ht⟩ := (minMaxIdx_spec W hn σ A).2 ⟨t, ht⟩ hval_t
        have hle2 : (⟨t, ht⟩ : Fin n) ≤ minMaxIdx W hn σ A := by
          by_contra hlt
          have hgt : (minMaxIdx W hn σ A).1 < t := Fin.lt_def.1 (lt_of_not_ge hlt)
          obtain ⟨_, l1, l2, hsplit, hnone1⟩ := List.find?_eq_some_iff_append.1 hf
          have hmem : (minMaxIdx W hn σ A).1 ∈ l1 ++ t :: l2 :=
            hsplit ▸ List.mem_range.2 (minMaxIdx W hn σ A).2
          rcases List.mem_append.1 hmem with h1 | h2
          · have hf1 := hnone1 _ h1
            have ht1 := (hpred_iff (minMaxIdx W hn σ A)).2 (minMaxIdx_spec W hn σ A).1
            rw [ht1] at hf1; exact Bool.noConfusion hf1
          · rcases List.mem_cons.1 h2 with hEq | h2'
            · omega
            · have hpwR : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
              rw [hsplit] at hpwR
              have hlt' := (List.pairwise_cons.1 (List.pairwise_append.1 hpwR).2.1).1 _ h2'
              omega
        have hEq : (⟨t, ht⟩ : Fin n) = minMaxIdx W hn σ A := le_antisymm hle2 hle1
        dsimp only [minMaxIdxList]
        rw [hf]
        exact congrArg Fin.val hEq
    by_cases hcond : p * agentUtilList p eff assign (ord.getD 0 0) + p <
        agentUtilList p eff assign (ord.getD (n - 1) 0)
    · have hcondZ := hcond_iff.1 hcond
      set kf := maxMinIdx W hn σ A
      set tf := minMaxIdx W hn σ A
      have hkA : ord.getD (maxMinIdxList n p eff ord assign) 0 = (σ kf).1 := by
        rw [hk_eq, hσ_getD kf]
      have htA : ord.getD (minMaxIdxList n p eff ord assign) 0 = (σ tf).1 := by
        rw [ht_eq, hσ_getD tf]
      have ht_pos : 0 < W.bundleVal (σ tf) (A.bundle (σ tf)) := by
        have h1 := (minMaxIdx_spec W hn σ A).1
        have h2 : 0 ≤ W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) := W.bundleVal_nonneg _ _
        nlinarith
      have hne_b : (A.bundle (σ tf)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, W.bundleVal_empty] at ht_pos
        exact lt_irrefl 0 ht_pos
      obtain ⟨g₀, hg₀⟩ := hne_b
      have hfg_ne : ((List.range m).find? fun g => assign.getD g none == some (σ tf).1) ≠ none := by
        intro hnone
        have h1 := List.find?_eq_none.1 hnone g₀.1 (List.mem_range.2 g₀.2)
        have h2 := mem_decodeAlloc_bundle.1 hg₀
        rw [h2] at h1; simp at h1
      cases hfg : (List.range m).find? (fun g => assign.getD g none == some (σ tf).1) with
      | none => exact absurd hfg hfg_ne
      | some g =>
        have hgm : g < m := List.mem_range.1 (List.mem_of_find?_eq_some hfg)
        have hfg_some := List.find?_some hfg
        have hown : assign.getD g none = some (σ tf).1 := beq_iff_eq.1 hfg_some
        have hstepEq : phase3StepList n m p eff ord assign = listSet assign g (some (σ kf).1) := by
          dsimp only [phase3StepList]
          rw [ite_eq_left hcond, hkA, htA, hfg]; rfl
        rw [hstepEq]
        refine ⟨validAssign_listSet hv (σ kf).2,
          isPhase3Step_of_cond hcondZ (g := ⟨g, hgm⟩) (mem_decodeAlloc_bundle.2 hown)
            (decodeAlloc_listSet_of_mem hv (g := ⟨g, hgm⟩) (v := σ tf) (u := σ kf) hown)⟩
    · have hcondZ : ¬ ((p : ℤ) * W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) + (p : ℤ) <
          W.bundleVal (σ ⟨n - 1, hn1⟩) (A.bundle (σ ⟨n - 1, hn1⟩))) :=
        fun h => hcond (hcond_iff.2 h)
      have hstepEq : phase3StepList n m p eff ord assign = assign := by
        dsimp only [phase3StepList]
        exact ite_eq_right hcond
      rw [hstepEq]
      exact ⟨hv, isPhase3Step_of_not_cond hcondZ rfl⟩
  have hlseq_valid : ∀ r : ℕ, ValidAssign n m (lseq r) := by
    intro r
    induction r with
    | zero => exact hv2
    | succ r ih =>
      simp only [lseq, Function.iterate_succ_apply']
      exact (hstep_valid _ ih).1
  have hbase : Phase3Inv W (p : ℤ) hn σ (seq 0) := by
    have hmin := minUtility_eq_first_of_monotone (hn := hn) hmono2
    refine ⟨hcomp2, hmono2, fun i hi => hmin ▸ hwf2 i hi, ?_⟩
    change IsLeximaxHeavyOfCard W (p : ℤ) (heavyPart W (p : ℤ) (decodeAlloc n m a2))
    rw [hH2]
    exact isLeximaxHeavyOfCard_of_isLeximaxHeavy hlex1
  have hinit_all : ∀ g : Fin m, (∃ i : Fin n, W.weight i g = (p : ℤ)) →
      g ∈ (heavyPart W (p : ℤ) (seq 0)).allocatedGoods := by
    intro g hg
    change g ∈ (heavyPart W (p : ℤ) (decodeAlloc n m a2)).allocatedGoods
    rw [hH2]
    exact hall1 g hg
  have hsteps : ∀ r : ℕ, IsPhase3Step W (p : ℤ) hn σ (seq r) (seq (r + 1)) := fun r => by
    have h1 := (hstep_valid (lseq r) (hlseq_valid r)).2
    simpa only [seq, lseq, Function.iterate_succ_apply'] using h1
  have hopt := (phase3_seq_correct h2v hpZ hn hbase hinit_all hsteps).2.2
  have hv_final : ValidAssign n m (twoValueMaxNSWList (n, m, p, heavy)) := hlseq_valid m
  rw [effHeavyMatrix_decode hp] at hopt
  exact ⟨hv_final, hopt⟩

/-- **Theorem 10** (`\label{IntegerResult}`, `main.tex:102-104, 818-820`): There exists a
polynomial-time multi-tape Turing-machine algorithm (`ComputableInPolyTime`) that solves the
Nash Social Welfare problem for every well-formed integral 2-value instance `(1, p)` (`p ≥ 1`).
-/
theorem theorem_10_integerResult :
    ∃ alg : IntegralInstance → List (Option ℕ),
      ComputableInPolyTime alg encIntegralInstance encAlloc ∧
      ∀ inst : IntegralInstance, WellFormedIntegralInstance inst →
        let (n, m, p, heavy) := inst
        let W := decodeIntegralValuation n m p heavy
        let A := decodeAlloc n m (alg inst)
        ValidAssign n m (alg inst) ∧
        W.IsMaxNashWelfare A ∧
        ∀ B : BundleAllocation n m, B.IsComplete →
          nashSocialWelfare (toRealValuation W) B ≤ nashSocialWelfare (toRealValuation W) A := by
  refine ⟨twoValueMaxNSWList, twoValueMaxNSWList_polyTime, ?_⟩
  rintro ⟨n, m, p, heavy⟩ hwf
  obtain ⟨hv, hopt⟩ := twoValueMaxNSWList_isMaxNashWelfare hwf
  have hn : 0 < n := (wellFormedIntegralInstance_iff n m p heavy |>.1 hwf).1
  refine ⟨hv, hopt, fun B hB =>
    nashSocialWelfare_le_of_isMaxNashWelfare hn (isMaxNashWelfare_toReal_iff.2 hopt) hB⟩

end Phase2And3List

end Papers.arxiv_2106_14816
