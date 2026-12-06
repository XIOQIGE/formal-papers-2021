module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa, Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", arXiv:2107.00223,
   https://arxiv.org/abs/2107.00223. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2107_00223.Defs
public import Papers.arxiv_2107_00223.BinarySearch

import CslibFrontier.Computability.Circuit.Depth
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary-Search Tree Embedding and Prefix State for Discretized Circuit Simulation

Helper infrastructure for Appendix 7.6 of `arXiv:2107.00223`: embeds ordered binary search trees
into `Program WeightedThreshold.signature` while tracking exact leaf evaluations, depths, simple
DAG integer weights, and activity bounds.
-/

public section

namespace Papers.arxiv_2107_00223

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-- Specification of a threshold gate with integer input weights and duplicate-free references
to prior gates in a `Program WeightedThreshold.signature`. -/
structure SparseGateSpec (n cur : ℕ) where
  /-- Integer weights on the `2 * n` Boolean inputs. -/
  wx : Fin (2 * n) → ℤ
  /-- List of referenced prior gate indices. -/
  gateRefs : List (Fin cur)
  gateRefs_nodup : gateRefs.Nodup
  /-- Integer weights on the referenced prior gates. -/
  wg : Fin gateRefs.length → ℤ
  /-- Real threshold value of the gate. -/
  threshold : ℝ

/-- Convert a `SparseGateSpec` into a `Line WeightedThreshold.signature (2 * n) cur`. -/
def SparseGateSpec.toLine {n cur : ℕ} (g : SparseGateSpec n cur) :
    Line WeightedThreshold.signature (2 * n) cur where
  op :=
    { arity := 2 * n + g.gateRefs.length
      weight := Fin.addCases (fun i => (g.wx i : ℝ)) (fun j => (g.wg j : ℝ))
      threshold := g.threshold }
  wires := Fin.addCases Wire.input (fun j => Wire.gate (g.gateRefs[j]))

theorem SparseGateSpec.toLine_wires_injective {n cur : ℕ} (g : SparseGateSpec n cur) :
    Function.Injective g.toLine.wires := by
  intro a b hab
  revert hab
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · refine Fin.addCases (fun i' => ?_) (fun j' => ?_) b
    · intro h; simp only [SparseGateSpec.toLine, Fin.addCases_left, Wire.input.injEq] at h
      exact congrArg (Fin.castAdd _) h
    · intro h; simp [SparseGateSpec.toLine] at h
  · refine Fin.addCases (fun i' => ?_) (fun j' => ?_) b
    · intro h; simp [SparseGateSpec.toLine] at h
    · intro h
      simp only [SparseGateSpec.toLine, Fin.addCases_right, Wire.gate.injEq] at h
      have hij := (List.Nodup.getElem_inj_iff g.gateRefs_nodup).mp h
      exact congrArg (Fin.natAdd (2 * n)) (Fin.ext hij)

theorem SparseGateSpec.toLine_eval {n cur : ℕ} (g : SparseGateSpec n cur)
    (x : Fin (2 * n) → Bool) (z : Fin cur → Bool) :
    g.toLine.eval WeightedThreshold.interpretation x z =
      decide (g.threshold ≤
        (∑ i : Fin (2 * n), (g.wx i : ℝ) * ((x i).toNat : ℝ)) +
        (∑ j : Fin g.gateRefs.length, (g.wg j : ℝ) * ((z (g.gateRefs[j])).toNat : ℝ))) := by
  change decide (g.threshold ≤
    ∑ t : Fin (2 * n + g.gateRefs.length),
      g.toLine.op.weight t * ((Wire.elim x z (g.toLine.wires t)).toNat : ℝ)) = _
  rw [Fin.sum_univ_add]
  simp only [SparseGateSpec.toLine, Fin.addCases_left, Fin.addCases_right,
    Wire.elim_input, Wire.elim_gate]

theorem SparseGateSpec.toLine_weights {n cur W : ℕ} (g : SparseGateSpec n cur)
    (hxi : ∀ i, |g.wx i| ≤ (W : ℤ)) (hgj : ∀ j, |g.wg j| ≤ (W : ℤ)) :
    ∀ a, ∃ k : ℤ, g.toLine.op.weight a = (k : ℝ) ∧ |k| ≤ (W : ℤ) := by
  intro a
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · exact ⟨g.wx i, by simp [SparseGateSpec.toLine], hxi i⟩
  · exact ⟨g.wg j, by simp [SparseGateSpec.toLine], hgj j⟩

theorem SparseGateSpec.depths_gate_last_le {n cur D : ℕ}
    (p : Program WeightedThreshold.signature (2 * n) cur) (g : SparseGateSpec n cur)
    (hD : ∀ j : Fin g.gateRefs.length, p.depths (g.gateRefs[j]) ≤ D) :
    (p.gate g.toLine).depths (Fin.last cur) ≤ D + 1 := by
  have h := Program.depthsWith_gate_last 1 p g.toLine
  simp only [Program.depthsWith_one, Program.wireDepthsWith_one] at h
  rw [h, Line.depthWith_eq_sup, Pi.one_apply]
  refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) 1
  refine Fin.addCases (fun _ => ?_) (fun j => ?_) a
  · simp [SparseGateSpec.toLine, Program.wireDepths]
  · simp only [SparseGateSpec.toLine, Fin.addCases_right, Program.wireDepths, Wire.elim_gate]
    exact hD j

/-- Append a single `SparseGateSpec` onto `p`, preserving `HasSimpleIntWeightsLe`. -/
theorem hasSimpleIntWeightsLe_gate_sparse {n cur W : ℕ}
    (p : Program WeightedThreshold.signature (2 * n) cur)
    (hp : HasSimpleIntWeightsLe p W) (g : SparseGateSpec n cur)
    (hxi : ∀ i, |g.wx i| ≤ (W : ℤ)) (hgj : ∀ j, |g.wg j| ≤ (W : ℤ)) :
    HasSimpleIntWeightsLe (p.gate g.toLine) W :=
  hasSimpleIntWeightsLe_gate hp g.toLine g.toLine_wires_injective (g.toLine_weights hxi hgj)

/-- Embed a single binary search tree `T` into a partial threshold program `p`, given fixed input
weights `wx : Fin (2 * n) → ℤ`, fixed prior-leaf references `leafRefs` with weights `wleaf`, and
margin `W : ℕ`. Every node `s ∈ T.validPaths` gets a gate index `nodeIdx s` evaluating to
`bsEval T W (pot a b) s` with depth `≤ D₀ + s.length + 1`. -/
structure EmbeddedBST (n : ℕ) (T : BSTree) (W : ℕ) (prior : ℕ)
    (p0 : Program WeightedThreshold.signature (2 * n) prior)
    (pot : (Fin n → Bool) → (Fin n → Bool) → ℤ) (D₀ : ℕ) where
  /-- Number of threshold gates appended to `p0` for the BST nodes. -/
  added : ℕ
  /-- Extended threshold program containing `p0` followed by the BST node gates. -/
  prog : Program WeightedThreshold.signature (2 * n) (prior + added)
  added_eq : added = T.validPaths.card
  preserves_eval : ∀ x (j : Fin prior),
    prog.eval WeightedThreshold.interpretation x (j.castAdd added) =
      p0.eval WeightedThreshold.interpretation x j
  preserves_depths : ∀ j : Fin prior,
    prog.depths (j.castAdd added) = p0.depths j
  /-- Bijection mapping each valid BST path `s` to its appended gate offset in `Fin added`. -/
  nodeIdx : { s : List Bool // s ∈ T.validPaths } → Fin added
  nodeIdx_bijective : Function.Bijective nodeIdx
  eval_node : ∀ (a b : Fin n → Bool) (s : { s : List Bool // s ∈ T.validPaths }),
    prog.eval WeightedThreshold.interpretation
      (WeightedThreshold.inputOfSplit (splitInputs n) a b)
      (Fin.natAdd prior (nodeIdx s)) = bsEval T W (pot a b) s.1
  depth_node : ∀ (s : { s : List Bool // s ∈ T.validPaths }),
    prog.depths (Fin.natAdd prior (nodeIdx s)) ≤ D₀ + s.1.length + 1
  weights_ok : HasSimpleIntWeightsLe prog W

/-- Append a list of `List Bool` paths sorted in non-decreasing length order onto `p0`, realizing
`EmbeddedBST`. -/
theorem exists_embeddedBST {n W prior D₀ : ℕ}
    (p0 : Program WeightedThreshold.signature (2 * n) prior)
    (hp0W : HasSimpleIntWeightsLe p0 W)
    (T : BSTree)
    (wx : Fin (2 * n) → ℤ) (hwx : ∀ i, |wx i| ≤ (W : ℤ))
    (leafRefs : List (Fin prior)) (hleaf_nodup : leafRefs.Nodup)
    (hleaf_dep : ∀ j : Fin leafRefs.length, p0.depths (leafRefs[j]) ≤ D₀)
    (wleaf : Fin leafRefs.length → ℤ) (hwleaf : ∀ j, |wleaf j| ≤ (W : ℤ))
    (pot : (Fin n → Bool) → (Fin n → Bool) → ℤ)
    (hpot : ∀ a b : Fin n → Bool,
      (pot a b : ℝ) =
        (∑ i : Fin (2 * n), (wx i : ℝ) *
          ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℝ)) +
        (∑ j : Fin leafRefs.length, (wleaf j : ℝ) *
          ((p0.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (leafRefs[j])).toNat : ℝ))) :
    Nonempty (EmbeddedBST n T W prior p0 pot D₀) := by
  classical
  -- Order `T.validPaths` by non-decreasing path length so all proper prefixes precede `s`.
  let pathsList : List (List Bool) :=
    T.validPaths.toList.mergeSort (fun s₁ s₂ => decide (s₁.length ≤ s₂.length))
  have hperm : pathsList.Perm T.validPaths.toList := List.mergeSort_perm _ _
  have hlen_list : pathsList.length = T.validPaths.card :=
    hperm.length_eq.trans (Finset.length_toList _)
  have hnodup_list : pathsList.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem_list : ∀ s, s ∈ pathsList ↔ s ∈ T.validPaths := fun s =>
    hperm.mem_iff.trans Finset.mem_toList
  have hsorted_list : pathsList.Pairwise (fun s₁ s₂ => s₁.length ≤ s₂.length) := by
    have hp := List.pairwise_mergeSort
      (le := fun s₁ s₂ : List Bool => decide (s₁.length ≤ s₂.length))
      (fun a b c h1 h2 => by simp_all; omega)
      (fun a b => by simp; omega) T.validPaths.toList
    exact hp.imp fun h => by simpa using h
  have hprefix_before : ∀ (idx : ℕ) (hidx : idx < pathsList.length) (k : ℕ)
      (hk : k < (pathsList[idx]'hidx).length),
      ∃ (idx' : ℕ) (hidx' : idx' < idx),
        pathsList[idx']'(lt_trans hidx' hidx) = (pathsList[idx]'hidx).take k := by
    intro idx hidx k hk
    set s := pathsList[idx]'hidx
    have hsval : s ∈ T.validPaths := (hmem_list s).mp (List.getElem_mem hidx)
    have htake_i : s.take k ∈ T.internalPaths := T.take_mem_internalPaths hsval hk
    have htake_v : s.take k ∈ T.validPaths := by
      rw [T.validPaths_eq_union.1]; exact Finset.mem_union_left _ htake_i
    obtain ⟨idx', hidx'_lt, heq⟩ := List.mem_iff_getElem.mp ((hmem_list _).mpr htake_v)
    refine ⟨idx', ?_, heq⟩
    by_contra hge
    have hle : idx ≤ idx' := Nat.le_of_not_lt hge
    have hlen_lt : (pathsList[idx']'hidx'_lt).length < s.length := by
      rw [heq, List.length_take, Nat.min_eq_left (le_of_lt hk)]; exact hk
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact absurd hlen_lt (lt_irrefl _)
    · have hp := List.pairwise_iff_getElem.mp hsorted_list idx idx' hidx hidx'_lt hlt
      dsimp only [s] at hlen_lt
      omega
  -- Inductively append the first `m ≤ pathsList.length` gates.
  have hbuild : ∀ (m : ℕ) (hm : m ≤ pathsList.length),
      ∃ (prog : Program WeightedThreshold.signature (2 * n) (prior + m)),
        (∀ x (j : Fin prior),
          prog.eval WeightedThreshold.interpretation x (j.castAdd m) =
            p0.eval WeightedThreshold.interpretation x j) ∧
        (∀ j : Fin prior, prog.depths (j.castAdd m) = p0.depths j) ∧
        (∀ (a b : Fin n → Bool) (r : Fin m),
          prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (Fin.natAdd prior r) =
            bsEval T W (pot a b) (pathsList[r.1]'(lt_of_lt_of_le r.isLt hm))) ∧
        (∀ (r : Fin m),
          prog.depths (Fin.natAdd prior r) ≤
            D₀ + (pathsList[r.1]'(lt_of_lt_of_le r.isLt hm)).length + 1) ∧
        HasSimpleIntWeightsLe prog W := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨p0, fun _ _ => rfl, fun _ => rfl, fun _ _ r => r.elim0, fun r => r.elim0, hp0W⟩
    | succ m ih =>
      intro hm
      obtain ⟨prog, hpe, hpd, hev, hdep, hWprog⟩ := ih (Nat.le_of_succ_le hm)
      have hm_lt : m < pathsList.length := hm
      set s := pathsList[m]'hm_lt
      -- Gather prefix gate indices for `k : Fin s.length`.
      let prefIdx (k : Fin s.length) : Fin m :=
        let ex := hprefix_before m hm_lt k.1 k.isLt
        ⟨Classical.choose ex, Classical.choose (Classical.choose_spec ex)⟩
      have hprefIdx_eq : ∀ k : Fin s.length,
          pathsList[(prefIdx k).1]'(lt_trans (prefIdx k).isLt hm_lt) = s.take k.1 := by
        intro k
        exact Classical.choose_spec (Classical.choose_spec (hprefix_before m hm_lt k.1 k.isLt))
      have hprefIdx_inj : Function.Injective prefIdx := by
        intro k₁ k₂ heq
        have h1 := hprefIdx_eq k₁
        have h2 := hprefIdx_eq k₂
        rw [heq] at h1
        have hlen12 := congrArg List.length (h1.symm.trans h2)
        rw [List.length_take, List.length_take, Nat.min_eq_left (le_of_lt k₁.isLt),
          Nat.min_eq_left (le_of_lt k₂.isLt)] at hlen12
        exact Fin.ext hlen12
      let leafRefs' : List (Fin (prior + m)) := leafRefs.map (Fin.castAdd m)
      let prefRefs : List (Fin (prior + m)) :=
        (List.finRange s.length).map fun k => Fin.natAdd prior (prefIdx k)
      have hrefs_nodup : (leafRefs' ++ prefRefs).Nodup := by
        rw [List.nodup_append]
        refine ⟨hleaf_nodup.map (Fin.castAdd_injective prior m), ?_, ?_⟩
        · exact (List.nodup_finRange s.length).map fun k₁ k₂ h =>
            hprefIdx_inj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        · intro x hx y hy
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
          intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
      have hlen_refs : (leafRefs' ++ prefRefs).length = leafRefs.length + s.length := by
        simp [leafRefs', prefRefs]
      let wgSpec : Fin (leafRefs' ++ prefRefs).length → ℤ := fun j =>
        if h : j.1 < leafRefs.length then
          wleaf ⟨j.1, h⟩
        else
          if s[j.1 - leafRefs.length]'(by omega) then (W : ℤ) else -(W : ℤ)
      let spec : SparseGateSpec n (prior + m) :=
        { wx := wx
          gateRefs := leafRefs' ++ prefRefs
          gateRefs_nodup := hrefs_nodup
          wg := wgSpec
          threshold := ((T.pivotAt s + (W : ℤ) * (s.count true : ℤ) : ℤ) : ℝ) }
      have hspec_wg : ∀ j, |spec.wg j| ≤ (W : ℤ) := by
        intro j
        simp only [spec, wgSpec]
        split_ifs
        · exact hwleaf _
        · simp
        · simp
      refine ⟨prog.gate spec.toLine, ?_, ?_, ?_, ?_,
        hasSimpleIntWeightsLe_gate_sparse prog hWprog spec hwx hspec_wg⟩
      · intro x j
        exact (Program.eval_gate_castSucc prog spec.toLine _ x (j.castAdd m)).trans (hpe x j)
      · intro j
        have h := Program.depthsWith_gate_castSucc 1 prog spec.toLine (j.castAdd m)
        simp only [Program.depthsWith_one] at h
        exact h.trans (hpd j)
      · intro a b r
        refine Fin.lastCases ?_ (fun r' => ?_) r
        · change (prog.gate spec.toLine).eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (Fin.last (prior + m)) = _
          rw [Program.eval_gate_last, SparseGateSpec.toLine_eval]
          -- Split the sum over `Fin (leafRefs' ++ prefRefs).length` into `leafRefs` + `prefRefs`.
          let eLen : Fin (leafRefs.length + s.length) ≃ Fin spec.gateRefs.length :=
            finCongr hlen_refs.symm
          have hsum_split :
              (∑ j : Fin spec.gateRefs.length, (spec.wg j : ℝ) *
                ((prog.eval WeightedThreshold.interpretation
                  (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                  (spec.gateRefs[j])).toNat : ℝ)) =
              (∑ j : Fin leafRefs.length, (wleaf j : ℝ) *
                ((p0.eval WeightedThreshold.interpretation
                  (WeightedThreshold.inputOfSplit (splitInputs n) a b) (leafRefs[j])).toNat : ℝ)) +
              (∑ k : Fin s.length, (if s[k] then (W : ℝ) else -(W : ℝ)) *
                ((bsEval T W (pot a b) (s.take k.1)).toNat : ℝ)) := by
            rw [← eLen.sum_comp, Fin.sum_univ_add]
            congr 1
            · refine Finset.sum_congr rfl fun j _ => ?_
              have hjlt : j.1 < leafRefs'.length := by simp [leafRefs']
              have hget : spec.gateRefs[eLen (j.castAdd s.length)] = (leafRefs[j]).castAdd m := by
                simp only [spec, eLen, Fin.getElem_fin, finCongr_apply, Fin.val_cast,
                  Fin.val_castAdd, List.getElem_append_left hjlt, leafRefs', List.getElem_map]
              have hwg_eq : spec.wg (eLen (j.castAdd s.length)) = wleaf j := by
                simp [spec, wgSpec, eLen]
              rw [hget, hwg_eq, hpe]
            · refine Finset.sum_congr rfl fun k _ => ?_
              have hkge : ¬ (leafRefs.length + k.1 < leafRefs'.length) := by simp [leafRefs']
              have hget : spec.gateRefs[eLen (Fin.natAdd leafRefs.length k)] =
                  Fin.natAdd prior (prefIdx k) := by
                simp only [spec, eLen, Fin.getElem_fin, finCongr_apply, Fin.val_cast,
                  Fin.val_natAdd, List.getElem_append_right (Nat.le_of_not_lt hkge), leafRefs',
                  List.length_map, Nat.add_sub_cancel_left, prefRefs, List.getElem_map,
                  List.getElem_finRange, Fin.cast_mk, Fin.eta]
              have hwg_eq : (spec.wg (eLen (Fin.natAdd leafRefs.length k)) : ℝ) =
                  if s[k] then (W : ℝ) else -(W : ℝ) := by
                simp only [spec, wgSpec, eLen, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
                have hnot : ¬ (leafRefs.length + k.1 < leafRefs.length) := by omega
                simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
                cases s[k] <;> simp
              rw [hget, hwg_eq, hev a b (prefIdx k), hprefIdx_eq k]
          rw [hsum_split, ← add_assoc, ← hpot a b]
          have hcast_rhs : (pot a b : ℝ) +
              (∑ k : Fin s.length, (if s[k] then (W : ℝ) else -(W : ℝ)) *
                ((bsEval T W (pot a b) (s.take k.1)).toNat : ℝ)) =
              ((pot a b + ∑ k : Fin s.length,
                (if s[k] then (W : ℤ) else -(W : ℤ)) *
                  ((bsEval T W (pot a b) (s.take k.1)).toNat : ℤ) : ℤ) : ℝ) := by
            push_cast
            rfl
          rw [hcast_rhs, Bool.eq_iff_iff, decide_eq_true_eq, bsEval_eq_true_iff]
          exact Int.cast_le
        · exact (Program.eval_gate_castSucc prog spec.toLine _ _ (Fin.natAdd prior r')).trans
            (hev a b r')
      · intro r
        refine Fin.lastCases ?_ (fun r' => ?_) r
        · change (prog.gate spec.toLine).depths (Fin.last (prior + m)) ≤ D₀ + s.length + 1
          refine spec.depths_gate_last_le prog fun j => ?_
          by_cases hlt : j.1 < leafRefs'.length
          · have hlt' : j.1 < leafRefs.length := by simpa [leafRefs'] using hlt
            have hget : spec.gateRefs[j] = (leafRefs[j.1]'hlt').castAdd m := by
              simp [spec, List.getElem_append_left hlt, leafRefs']
            rw [hget, hpd]
            exact (hleaf_dep ⟨j.1, hlt'⟩).trans (Nat.le_add_right D₀ s.length)
          · have hge : leafRefs.length ≤ j.1 := by simpa [leafRefs'] using Nat.le_of_not_lt hlt
            have hk_lt : j.1 - leafRefs.length < s.length := by
              have hlt_len : j.1 < leafRefs.length + s.length := hlen_refs ▸ j.isLt
              omega
            let k : Fin s.length := ⟨j.1 - leafRefs.length, hk_lt⟩
            have hget : spec.gateRefs[j] = Fin.natAdd prior (prefIdx k) := by
              simp only [spec, Fin.getElem_fin,
                List.getElem_append_right (Nat.le_of_not_lt hlt), leafRefs', List.length_map,
                prefRefs, List.getElem_map, List.getElem_finRange, Fin.cast_mk, k]
            rw [hget]
            have hd := hdep (prefIdx k)
            rw [hprefIdx_eq k, List.length_take, Nat.min_eq_left (le_of_lt k.isLt)] at hd
            omega
        · have h := Program.depthsWith_gate_castSucc 1 prog spec.toLine (Fin.natAdd prior r')
          simp only [Program.depthsWith_one] at h
          exact h.trans_le (hdep r')
  obtain ⟨prog, hpe, hpd, hev, hdep, hWprog⟩ := hbuild pathsList.length le_rfl
  let equivIdx : { s : List Bool // s ∈ T.validPaths } ≃ Fin pathsList.length :=
    { toFun := fun s =>
        have hmem := (hmem_list s.1).mpr s.2
        ⟨pathsList.idxOf s.1, List.idxOf_lt_length_iff.mpr hmem⟩
      invFun := fun i => ⟨pathsList[i.1]'i.isLt, (hmem_list _).mp (List.getElem_mem i.isLt)⟩
      left_inv := fun s => Subtype.ext (List.getElem_idxOf _)
      right_inv := fun i => Fin.ext (List.Nodup.idxOf_getElem hnodup_list i.1 i.isLt) }
  refine ⟨{
    added := pathsList.length
    prog := prog
    added_eq := hlen_list
    preserves_eval := hpe
    preserves_depths := hpd
    nodeIdx := equivIdx
    nodeIdx_bijective := equivIdx.bijective
    eval_node := fun a b s => by
      have h := hev a b (equivIdx s)
      have hget : pathsList[(equivIdx s).1]'(equivIdx s).isLt = s.1 := List.getElem_idxOf _
      rwa [hget] at h
    depth_node := fun s => by
      have h := hdep (equivIdx s)
      have hget : pathsList[(equivIdx s).1]'(equivIdx s).isLt = s.1 := List.getElem_idxOf _
      rwa [hget] at h
    weights_ok := hWprog }⟩

/-- Partial simulation state after processing the first `m ≤ c.size` gates of `c`. -/
structure SimPrefix {n : ℕ} (act : ℝ → ℝ) (c : DiscretizedCircuit n)
    (α : ℝ) (W M H : ℕ) (m : ℕ) (hm : m ≤ c.size) where
  /-- Total number of threshold gates built so far. -/
  total : ℕ
  /-- Threshold program simulating the first `m` gates of `c`. -/
  prog : Program WeightedThreshold.signature (2 * n) total
  /-- For each processed gate `g < m`, list of leaf gate indices paired with their output value. -/
  leaves : Fin m → List (Fin total × ℝ)
  leaves_nodup : ∀ g : Fin m, ((leaves g).map Prod.fst).Nodup
  leaves_disjoint : Pairwise fun g₁ g₂ : Fin m =>
    ∀ x ∈ (leaves g₁).map Prod.fst, x ∉ (leaves g₂).map Prod.fst
  -- Every leaf of gate `g` has depth `≤ c.program.depths g * H`.
  leaves_depth : ∀ (g : Fin m) (p : Fin total × ℝ), p ∈ leaves g →
    prog.depths p.1 ≤ c.program.depths ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ * H
  -- Every leaf value `v` is an attained output of gate `g` on some input `(a₀, b₀)`.
  leaves_attained : ∀ (g : Fin m) (p : Fin total × ℝ), p ∈ leaves g →
    ∃ a₀ b₀ : Fin n → Bool,
      p.2 = c.program.eval (discretizedInterpretation act) (realInputOfSplit n a₀ b₀)
        ⟨g.1, lt_of_lt_of_le g.isLt hm⟩
  -- Weighted sum of leaves of `g` reproduces `c.program.eval ... g` exactly on every `(a, b)`.
  leaves_eval_sum : ∀ (g : Fin m) (a b : Fin n → Bool),
    (∑ r : Fin (leaves g).length,
      ((leaves g)[r]).2 *
        ((prog.eval WeightedThreshold.interpretation
          (WeightedThreshold.inputOfSplit (splitInputs n) a b) ((leaves g)[r]).1).toNat : ℝ)) =
    c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b)
      ⟨g.1, lt_of_lt_of_le g.isLt hm⟩
  /-- For each classifier gate `g < m`, the single threshold gate index simulating `g`. -/
  clfGate : (g : Fin m) → (c.program.lines ⟨g.1, lt_of_lt_of_le g.isLt hm⟩).op.isClassifier = true →
    Fin total
  clfGate_eval : ∀ (g : Fin m) (hcl : _) (a b : Fin n → Bool),
    prog.eval WeightedThreshold.interpretation
      (WeightedThreshold.inputOfSplit (splitInputs n) a b) (clfGate g hcl) =
    decide (c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b)
      ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ ≠ 0)
  clfGate_depth : ∀ (g : Fin m) (hcl : _),
    prog.depths (clfGate g hcl) ≤ c.program.depths ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ * H
  -- Size bound: `total ≤ ∑_{g < m} (if isClassifier g then 1 else 2 * M)`.
  total_le : total ≤ ∑ g : Fin m,
    if (c.program.lines ⟨g.1, lt_of_lt_of_le g.isLt hm⟩).op.isClassifier then 1 else 2 * M
  -- Activity bound: active gates in `prog` on `(a, b)` are at most `H` times nonzero gates `< m`.
  active_le : ∀ a b : Fin n → Bool,
    (Finset.univ.filter fun j : Fin total =>
      prog.eval WeightedThreshold.interpretation
        (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = true).card ≤
    H * (Finset.univ.filter fun g : Fin m =>
      c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b)
        ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ ≠ 0).card
  weights_ok : HasSimpleIntWeightsLe prog W

/-- Helper: flatten all prior leaves `(g, (idx, val))` for `g : Fin m` into a single `List` of
`(Fin total × ℝ)` with `Nodup` gate indices and integer weights against a target gate `gt`. -/
theorem flatten_prior_leaves {n : ℕ} {act : ℝ → ℝ} {c : DiscretizedCircuit n}
    {α : ℝ} {W M H m : ℕ} {hm : m ≤ c.size}
    (pref : SimPrefix act c α W M H m hm)
    (gt : Fin c.size) (w : ℕ) (hwW : w ≤ W)
    (hdiscW : ∀ (g h : Fin c.size) (a b : Fin n → Bool),
      ∃ k : ℤ, α * (discGateWeight c.program g h *
        c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b) h) = (k : ℝ) ∧
        |k| ≤ (w : ℤ))
    (hdep_gt : ∀ (g : Fin m),
      discGateWeight c.program gt ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ ≠ 0 →
      c.program.depths ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ < c.program.depths gt) :
    ∃ (refs : List (Fin pref.total)) (_hnodup : refs.Nodup) (wg : Fin refs.length → ℤ),
      (∀ j : Fin refs.length, |wg j| ≤ (W : ℤ)) ∧
      (∀ j : Fin refs.length, pref.prog.depths (refs[j]) ≤ (c.program.depths gt - 1) * H) ∧
      (∀ a b : Fin n → Bool,
        (∑ j : Fin refs.length, (wg j : ℝ) *
          ((pref.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (refs[j])).toNat : ℝ)) =
        α * ∑ g : Fin m,
          discGateWeight c.program gt ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ *
            c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b)
              ⟨g.1, lt_of_lt_of_le g.isLt hm⟩) := by
  classical
  -- Keep only prior gates `g < m` with nonzero `discGateWeight c.program gt g`.
  let activePrior : List (Fin m) :=
    (List.finRange m).filter fun g =>
      decide (discGateWeight c.program gt ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ ≠ 0)
  have hap_nodup : activePrior.Nodup := (List.nodup_finRange m).filter _
  -- Pair each leaf `(idx, val)` of `g ∈ activePrior` with integer weight `α * w_{g,gt} * val`.
  let entryOf (g : Fin m) (p : Fin pref.total × ℝ) : Fin pref.total × ℤ :=
    let k : ℤ :=
      if hp : p ∈ pref.leaves g then
        let h := pref.leaves_attained g p hp
        let a₀ := Classical.choose h
        let b₀ := Classical.choose (Classical.choose_spec h)
        Classical.choose (hdiscW gt ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ a₀ b₀)
      else 0
    (p.1, k)
  have hentry_spec : ∀ (g : Fin m) (p : Fin pref.total × ℝ) (hp : p ∈ pref.leaves g),
      ((entryOf g p).2 : ℝ) =
        α * (discGateWeight c.program gt ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ * p.2) ∧
      |(entryOf g p).2| ≤ (W : ℤ) := by
    intro g p hp
    simp only [entryOf, hp, ↓reduceDIte]
    set h := pref.leaves_attained g p hp
    set a₀ := Classical.choose h
    set b₀ := Classical.choose (Classical.choose_spec h)
    have hval : p.2 = c.program.eval (discretizedInterpretation act)
        (realInputOfSplit n a₀ b₀) ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ :=
      Classical.choose_spec (Classical.choose_spec h)
    have hk := Classical.choose_spec (hdiscW gt ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ a₀ b₀)
    have heq : α * (discGateWeight c.program gt ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ * p.2) =
        ((Classical.choose (hdiscW gt ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ a₀ b₀) : ℤ) : ℝ) := by
      rw [hval]
      exact hk.1
    exact ⟨heq.symm, hk.2.trans (Int.ofNat_le.mpr hwW)⟩
  let flat : List (Fin pref.total × ℤ) :=
    activePrior.flatMap fun g => (pref.leaves g).map (entryOf g)
  let refs : List (Fin pref.total) := flat.map Prod.fst
  have hrefs_eq : refs = activePrior.flatMap fun g => (pref.leaves g).map Prod.fst := by
    simp only [refs, flat, List.map_flatMap, List.map_map]
    rfl
  have hrefs_nodup : refs.Nodup := by
    rw [hrefs_eq, List.nodup_flatMap]
    refine ⟨fun g _ => pref.leaves_nodup g, ?_⟩
    exact hap_nodup.imp fun {g₁ g₂} hne x h1 h2 => pref.leaves_disjoint hne x h1 h2
  have hlen_refs : refs.length = flat.length := List.length_map _
  let wg : Fin refs.length → ℤ := fun j => (flat[j.1]'(hlen_refs ▸ j.isLt)).2
  refine ⟨refs, hrefs_nodup, wg, ?_, ?_, ?_⟩
  · intro j
    have hmem : flat[j.1]'(hlen_refs ▸ j.isLt) ∈ flat := List.getElem_mem _
    rcases List.mem_flatMap.mp hmem with ⟨g, _, hmg⟩
    rcases List.mem_map.mp hmg with ⟨p, hp, heq⟩
    change |(flat[j.1]'(hlen_refs ▸ j.isLt)).2| ≤ (W : ℤ)
    rw [← heq]
    exact (hentry_spec g p hp).2
  · intro j
    have hmem : refs[j] ∈ activePrior.flatMap fun g => (pref.leaves g).map Prod.fst :=
      hrefs_eq ▸ List.getElem_mem j.isLt
    rcases List.mem_flatMap.mp hmem with ⟨g, hg, hmg⟩
    rcases List.mem_map.mp hmg with ⟨p, hp, heq⟩
    have hne : discGateWeight c.program gt ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ ≠ 0 := by
      have := (List.mem_filter.mp hg).2
      simpa using this
    have hdlt : c.program.depths ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ ≤ c.program.depths gt - 1 := by
      have := hdep_gt g hne; omega
    rw [← heq]
    exact (pref.leaves_depth g p hp).trans (Nat.mul_le_mul_right H hdlt)
  · intro a b
    -- Convert Fin-indexed sum over `refs` into `List.sum` over `flat`.
    have hsum_flat :
        (∑ j : Fin refs.length, (wg j : ℝ) *
          ((pref.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (refs[j])).toNat : ℝ)) =
        (flat.map fun e => (e.2 : ℝ) *
          ((pref.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) e.1).toNat : ℝ)).sum := by
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp [refs]) fun i hi1 hi2 => ?_
      simp [wg, refs]
    have hsum_flatMap : ∀ (l : List (Fin m)) (f : Fin m → List ℝ),
        (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := fun l f => by
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih]
    rw [hsum_flat]
    simp only [flat, List.map_flatMap]
    rw [hsum_flatMap activePrior]
    have hper_g : ∀ g ∈ activePrior,
        (((pref.leaves g).map (entryOf g)).map fun e => (e.2 : ℝ) *
          ((pref.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) e.1).toNat : ℝ)).sum =
        α * (discGateWeight c.program gt ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ *
          c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b)
            ⟨g.1, lt_of_lt_of_le g.isLt hm⟩) := by
      intro g _
      rw [← pref.leaves_eval_sum g a b, Finset.mul_sum, Finset.mul_sum, List.map_map]
      have hmap_eq : ((pref.leaves g).map ((fun e => (e.2 : ℝ) *
          ((pref.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) e.1).toNat : ℝ)) ∘ entryOf g)) =
          List.ofFn fun r : Fin (pref.leaves g).length =>
            ((entryOf g ((pref.leaves g)[r])).2 : ℝ) *
              ((pref.prog.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                ((pref.leaves g)[r]).1).toNat : ℝ) := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp [entryOf]
      rw [hmap_eq, List.sum_ofFn]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hspec := (hentry_spec g ((pref.leaves g)[r]) (List.getElem_mem r.isLt)).1
      rw [hspec]
      ring
    rw [List.map_congr_left hper_g, Finset.mul_sum]
    have hsum_active :
        (activePrior.map fun g => α * (discGateWeight c.program gt
          ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ *
          c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b)
            ⟨g.1, lt_of_lt_of_le g.isLt hm⟩)).sum =
        ∑ g ∈ activePrior.toFinset, α * (discGateWeight c.program gt
          ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ *
          c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b)
            ⟨g.1, lt_of_lt_of_le g.isLt hm⟩) := by
      rw [List.sum_toFinset _ hap_nodup]
    rw [hsum_active]
    refine Finset.sum_subset (Finset.subset_univ _) fun g _ hnot => ?_
    have h0 : discGateWeight c.program gt ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ = 0 := by
      by_contra hne
      apply hnot
      rw [List.mem_toFinset]
      exact List.mem_filter.mpr ⟨List.mem_finRange g, by simp [hne]⟩
    simp [h0]

end Papers.arxiv_2107_00223
