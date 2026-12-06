module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán M. Gilligan-Lee, "Computation in a
   general physical setting", arXiv:2108.11454, https://arxiv.org/abs/2108.11454, DOI:
   https://doi.org/10.1088/1751-8121/ac2007. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import Papers.arxiv_2108_11454.NonFreeTheorySteps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Ring

/-!
# Classical Reversible Gate Routing for `affineCircuitTheory`

This module develops the polynomial-time adjacent-`SWAP` gate router (`swapTwo`,
`compileGateCode`, `compileGateCodes`) for the finite rational gate set `affineGateSet`
(`NonFreeTheory.lean`, `NonFreeTheorySteps.lean`), compiling arbitrary classical reversible
`Cslib.Quantum.GateCode` circuits (`NOT`, `CNOT`, `Toffoli`) into foliated `affineGateSet` layers
for the proof of `AWPP ⊆ BGP affineCircuitTheory` (Theorem 8, `main.tex:277-280`) in
`NonFreeTheorySim.lean`.

## Main definitions

* `Papers.arxiv_2108_11454.swapTwo`: adjacent-`SWAP` gadget realizing `Equiv.swap a b` on a
  `W`-wire register without disturbing any other wire.
* `Papers.arxiv_2108_11454.swapNat`: natural-number transposition helper.
* `Papers.arxiv_2108_11454.compileGateCode`, `Papers.arxiv_2108_11454.compileGateCodes`:
  polynomial-time compilation of arbitrary classical reversible `Cslib.Quantum.GateCode` circuits
  into foliated `affineGateSet` layers.

## Main results

* `Papers.arxiv_2108_11454.RepresentsState.step_swapTwo`: exact `Equiv.swap` permutation
  semantics of `swapTwo`.
* `Papers.arxiv_2108_11454.RepresentsState.step_compileGateCode`,
  `RepresentsState.step_compileGateCodes`: exact `classicalStep` and `classicalUnrun` action.
* `Papers.arxiv_2108_11454.computableInPolyTime_mkLayer`, `computableInPolyTime_swapTwo`,
  `computableInPolyTime_compileGateCode`, `computableInPolyTime_compileGateCodes`:
  polynomial-time uniformity of layer generation and classical gate routing.
-/

public section

namespace Papers.arxiv_2108_11454

open Turing.MultiTapeTM Cslib.Quantum Cslib.Quantum.GateCode

/-! ### Part 1: Adjacent-`SWAP` routing gadget `swapTwo` -/

/-- Non-recursive adjacent-`SWAP` sequence realizing `Equiv.swap a b` on a `W`-wire register
without disturbing any wire outside `{a, b}`. -/
@[expose] def swapTwo (W a b : ℕ) : List LayerDesc :=
  let lo := min a b
  let hi := max a b
  if lo < hi then
    (List.range (hi - lo)).map (fun k => mkLayer (lo + k) 7 (W - 2 - (lo + k))) ++
    (List.range (hi - lo - 1)).map (fun k => mkLayer (hi - 2 - k) 7 (W - 2 - (hi - 2 - k)))
  else []

/-- Index-congruence lemma for `List.getElem` avoiding dependent-motive `rw` issues. -/
private theorem getElem_idx_congr {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Transport `RepresentsState` across an equality of layer indices `k₁ = k₂`. -/
private theorem RepresentsState.castIdx {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome} {k₁ k₂ : ℕ}
    {hk₁ : k₁ ≤ ds.length} {hk₂ : k₂ ≤ ds.length} (hEq : k₁ = k₂)
    {W : ℕ} {f : (Fin W → Bool) → ℝ}
    (h : RepresentsState hds z k₁ hk₁ W f) :
    RepresentsState hds z k₂ hk₂ W f := by
  subst hEq
  exact h

/-- Length upper bound `(swapTwo W a b).length ≤ 2 * W` whenever `a < W` and `b < W`. -/
theorem swapTwo_length_le {W a b : ℕ} (ha : a < W) (hb : b < W) :
    (swapTwo W a b).length ≤ 2 * W := by
  unfold swapTwo
  dsimp only
  split_ifs
  · simp; omega
  · simp

/-- Every layer of `swapTwo W a b` (for `a, b < W`) is a width-preserving `SWAP` layer (`g = 7`,
`inWidth = outWidth = W`). -/
theorem swapTwo_layers_spec {W a b : ℕ} (ha : a < W) (hb : b < W) :
    ∀ d ∈ swapTwo W a b, IsAffineLayer d ∧ d.2.1 < 10 ∧
      layerInWidth d = W ∧ layerOutWidth d = W := by
  intro d hd
  unfold swapTwo at hd
  dsimp only at hd
  split_ifs at hd with hlt
  · rcases List.mem_append.mp hd with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      refine ⟨isAffineLayer_mkLayer (by omega), by rw [mkLayer_gate]; omega, ?_, ?_⟩
      · simp only [layerInWidth_mkLayer, gateInWidth_seven]; omega
      · simp only [layerOutWidth_mkLayer, gateOutWidth_seven]; omega
    · rcases List.mem_map.mp h2 with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      refine ⟨isAffineLayer_mkLayer (by omega), by rw [mkLayer_gate]; omega, ?_, ?_⟩
      · simp only [layerInWidth_mkLayer, gateInWidth_seven]; omega
      · simp only [layerOutWidth_mkLayer, gateOutWidth_seven]; omega
  · simp at hd

/-- Propagate `RepresentsState` across an ascending run of adjacent swaps
`(lo, lo + 1), ..., (lo + d - 1, lo + d)`. -/
private theorem representsState_swapRunRight {ds : List LayerDesc}
    {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {W lo d k : ℕ} (hbound : lo + d < W) (hk : k + d ≤ ds.length)
    (hsub : ∀ j (hj : j < d), ds[k + j]'(by omega) = mkLayer (lo + j) 7 (W - 2 - (lo + j)))
    {f : (Fin W → Bool) → ℝ}
    (hprev : RepresentsState hds z k (by omega) W f) :
    RepresentsState hds z (k + d) hk W
      (fun u => f (fun i =>
        if i.val = lo then u ⟨lo + d, hbound⟩
        else if lo < i.val ∧ i.val ≤ lo + d then u ⟨i.val - 1, by omega⟩
        else u i)) := by
  induction d generalizing f with
  | zero =>
    refine hprev.congr fun u => congrArg f (funext fun i => ?_)
    by_cases h0 : i.val = lo
    · simp only [h0, add_zero, ↓reduceIte]; exact congrArg u (Fin.ext h0)
    · simp [h0]
  | succ d ih =>
    have hih := ih (by omega) (by omega) (fun j hj => hsub j (by omega)) hprev
    have hstep := hih.step_swapAdj (k := k + d) (by omega) (W := W) (a := lo + d)
      (by omega) (hsub d (Nat.lt_succ_self d))
    refine hstep.congr fun u => congrArg f (funext fun i => ?_)
    dsimp only [Function.comp_apply]
    by_cases h0 : i.val = lo
    · simp only [h0, ↓reduceIte, Equiv.swap_apply_left]
      exact congrArg u (Fin.ext (by dsimp only; omega))
    · by_cases hmid : lo < i.val ∧ i.val ≤ lo + d
      · have hne1 : (⟨i.val - 1, by omega⟩ : Fin W) ≠ ⟨lo + d, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hne2 : (⟨i.val - 1, by omega⟩ : Fin W) ≠ ⟨lo + d + 1, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hmid' : lo < i.val ∧ i.val ≤ lo + (d + 1) := by omega
        simp only [h0, hmid, hmid', and_self, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases htop : i.val = lo + (d + 1)
        · have hmid' : lo < i.val ∧ i.val ≤ lo + (d + 1) := by omega
          have hle : ¬ (i.val ≤ lo + d) := by omega
          have hi : i = ⟨lo + d + 1, by omega⟩ := Fin.ext (by omega)
          have hsw : Equiv.swap (⟨lo + d, by omega⟩ : Fin W) ⟨lo + d + 1, hbound⟩ i =
              ⟨lo + d, by omega⟩ :=
            (congrArg (Equiv.swap (⟨lo + d, by omega⟩ : Fin W) ⟨lo + d + 1, hbound⟩) hi).trans
              (Equiv.swap_apply_right _ _)
          simp only [h0, hle, hmid', and_false, and_self, ↓reduceIte, hsw]
          exact congrArg u (Fin.ext (by dsimp only; omega))
        · have hmid' : ¬ (lo < i.val ∧ i.val ≤ lo + (d + 1)) := by omega
          have hne1 : i ≠ ⟨lo + d, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hne2 : i ≠ ⟨lo + d + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp only [h0, hmid, hmid', ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Propagate `RepresentsState` across a descending run of adjacent swaps
`(hi - 2, hi - 1), ..., (hi - 1 - m, hi - m)`. -/
private theorem representsState_swapRunLeft {ds : List LayerDesc}
    {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {W hi m k : ℕ} (hhi : hi < W) (hm : m + 1 ≤ hi) (hk : k + m ≤ ds.length)
    (hsub : ∀ j (hj : j < m),
      ds[k + j]'(by omega) = mkLayer (hi - 2 - j) 7 (W - 2 - (hi - 2 - j)))
    {f : (Fin W → Bool) → ℝ}
    (hprev : RepresentsState hds z k (by omega) W f) :
    RepresentsState hds z (k + m) hk W
      (fun u => f (fun i =>
        if i.val = hi - 1 then u ⟨hi - 1 - m, by omega⟩
        else if h : hi - 1 - m ≤ i.val ∧ i.val < hi - 1 then u ⟨i.val + 1, by omega⟩
        else u i)) := by
  induction m generalizing f with
  | zero =>
    refine hprev.congr fun u => congrArg f (funext fun i => ?_)
    by_cases h0 : i.val = hi - 1
    · simp only [h0, Nat.sub_zero, ↓reduceIte]; exact congrArg u (Fin.ext h0)
    · simp [h0]
  | succ m ih =>
    have hih := ih (by omega) (by omega) (fun j hj => hsub j (by omega)) hprev
    have hstep := hih.step_swapAdj (k := k + m) (by omega) (W := W) (a := hi - 2 - m)
      (by omega) (hsub m (Nat.lt_succ_self m))
    refine hstep.congr fun u => congrArg f (funext fun i => ?_)
    dsimp only [Function.comp_apply]
    have hidx_eq : (⟨hi - 1 - m, by omega⟩ : Fin W) = ⟨hi - 2 - m + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    by_cases h0 : i.val = hi - 1
    · simp only [h0, ↓reduceIte]
      rw [hidx_eq, Equiv.swap_apply_right]
      exact congrArg u (Fin.ext (by dsimp only; omega))
    · by_cases hmid : hi - 1 - m ≤ i.val ∧ i.val < hi - 1
      · have hmid' : hi - 1 - (m + 1) ≤ i.val ∧ i.val < hi - 1 := by omega
        have hne1 : (⟨i.val + 1, by omega⟩ : Fin W) ≠ ⟨hi - 2 - m, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hne2 : (⟨i.val + 1, by omega⟩ : Fin W) ≠ ⟨hi - 2 - m + 1, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        simp only [h0, hmid, hmid', and_self, ↓reduceIte, ↓reduceDIte,
          Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases hbot : i.val = hi - 1 - (m + 1)
        · have hmid' : hi - 1 - (m + 1) ≤ i.val ∧ i.val < hi - 1 := by omega
          have hge : ¬ (hi - 1 - m ≤ i.val) := by omega
          have hi_fin : i = ⟨hi - 2 - m, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hsw : Equiv.swap (⟨hi - 2 - m, by omega⟩ : Fin W) ⟨hi - 2 - m + 1, by omega⟩ i =
              ⟨hi - 2 - m + 1, by omega⟩ :=
            (congrArg (Equiv.swap (⟨hi - 2 - m, by omega⟩ : Fin W) ⟨hi - 2 - m + 1, by omega⟩)
              hi_fin).trans (Equiv.swap_apply_left _ _)
          simp only [h0, hge, hmid', false_and, and_self, ↓reduceIte, ↓reduceDIte, hsw]
          exact congrArg u (Fin.ext (by dsimp only; omega))
        · have hmid' : ¬ (hi - 1 - (m + 1) ≤ i.val ∧ i.val < hi - 1) := by omega
          have hne1 : i ≠ ⟨hi - 2 - m, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hne2 : i ≠ ⟨hi - 2 - m + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp only [h0, hmid, hmid', ↓reduceIte, ↓reduceDIte,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Exact permutation semantics of `swapTwo W a b`: swaps wires `a` and `b` and fixes all other
wires. -/
theorem RepresentsState.step_swapTwo {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {W a b k : ℕ} (ha : a < W) (hb : b < W) (hk : k + (swapTwo W a b).length ≤ ds.length)
    (hsub : ∀ j (hj : j < (swapTwo W a b).length),
      ds[k + j]'(by omega) = (swapTwo W a b)[j])
    {f : (Fin W → Bool) → ℝ}
    (hprev : RepresentsState hds z k (by omega) W f) :
    RepresentsState hds z (k + (swapTwo W a b).length) hk W
      (fun u => f (u ∘ Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩)) := by
  let lo := min a b
  let hi := max a b
  by_cases hlt : lo < hi
  · have hswap_eq : swapTwo W a b =
        (List.range (hi - lo)).map (fun j => mkLayer (lo + j) 7 (W - 2 - (lo + j))) ++
        (List.range (hi - lo - 1)).map
          (fun j => mkLayer (hi - 2 - j) 7 (W - 2 - (hi - 2 - j))) := by
      simp [swapTwo, lo, hi, hlt]
    have hlen : (swapTwo W a b).length = (hi - lo) + (hi - lo - 1) := by
      rw [hswap_eq]; simp
    have h1 := representsState_swapRunRight (lo := lo) (d := hi - lo) (k := k)
      (by omega) (by omega)
      (fun j hj => by
        rw [hsub j (by omega)]
        simp [hswap_eq, List.getElem_append_left, hj])
      hprev
    have h2 := representsState_swapRunLeft (hi := hi) (m := hi - lo - 1) (k := k + (hi - lo))
      (by omega) (by omega) (by omega)
      (fun j hj => by
        have hget : ds[k + (hi - lo) + j]'(by omega) = ds[k + ((hi - lo) + j)]'(by omega) :=
          getElem_idx_congr ds _ _ (by omega)
        rw [hget, hsub ((hi - lo) + j) (by omega)]
        have hge :
            ((List.range (hi - lo)).map
              (fun j => mkLayer (lo + j) 7 (W - 2 - (lo + j)))).length ≤ hi - lo + j := by
          simp
        simp only [hswap_eq, List.getElem_append_right hge, List.length_map, List.length_range,
          Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range])
      h1
    have h2' := h2.castIdx (hk₂ := hk) (by omega)
    refine h2'.congr fun u => congrArg f (funext fun i => ?_)
    have hswap_lohi : Equiv.swap (⟨a, ha⟩ : Fin W) ⟨b, hb⟩ =
        Equiv.swap ⟨lo, by omega⟩ ⟨hi, by omega⟩ := by
      dsimp only [lo, hi]
      rcases le_total a b with hab | hba
      · simp [min_eq_left hab, max_eq_right hab]
      · rw [Equiv.swap_comm]; simp [min_eq_right hba, max_eq_left hba]
    rw [Function.comp_apply, hswap_lohi]
    have hlo_hi : lo + (hi - lo) = hi := by omega
    have hhi_lo : hi - 1 - (hi - lo - 1) = lo := by omega
    by_cases hi_lo : i.val = lo
    · have hi_fin : i = ⟨lo, by omega⟩ := Fin.ext hi_lo
      rw [hi_fin]
      have hne1 : ¬ (hi = hi - 1) := by omega
      have hne2 : ¬ (hi - 1 - (hi - lo - 1) ≤ hi ∧ hi < hi - 1) := by omega
      simp only [↓reduceIte, ↓reduceDIte, Equiv.swap_apply_left, hlo_hi, hne1, hne2]
    · by_cases hi_hi : i.val = hi
      · have hi_fin : i = ⟨hi, by omega⟩ := Fin.ext hi_hi
        rw [hi_fin]
        have hne_hl : hi ≠ lo := by omega
        have hmid : lo < hi ∧ hi ≤ lo + (hi - lo) := by omega
        simp only [hne_hl, hmid, and_self, ↓reduceIte, Equiv.swap_apply_right, hhi_lo]
      · by_cases hmid : lo < i.val ∧ i.val ≤ lo + (hi - lo)
        · have hne_lo : i ≠ ⟨lo, by omega⟩ := fun h => hi_lo (congrArg Fin.val h)
          have hne_hi : i ≠ ⟨hi, by omega⟩ := fun h => hi_hi (congrArg Fin.val h)
          have hne_top : ¬ (i.val - 1 = hi - 1) := by omega
          have hmid2 : hi - 1 - (hi - lo - 1) ≤ i.val - 1 ∧ i.val - 1 < hi - 1 := by omega
          simp only [hi_lo, hmid, hmid2, and_self, ↓reduceIte, ↓reduceDIte, hne_top,
            Equiv.swap_apply_of_ne_of_ne hne_lo hne_hi]
          exact congrArg u (Fin.ext (by dsimp only; omega))
        · have hne_lo : i ≠ ⟨lo, by omega⟩ := fun h => hi_lo (congrArg Fin.val h)
          have hne_hi : i ≠ ⟨hi, by omega⟩ := fun h => hi_hi (congrArg Fin.val h)
          have hne_top : ¬ (i.val = hi - 1) := by omega
          have hne_mid2 : ¬ (hi - 1 - (hi - lo - 1) ≤ i.val ∧ i.val < hi - 1) := by omega
          simp only [hi_lo, hmid, ↓reduceIte, ↓reduceDIte, hne_top, hne_mid2,
            Equiv.swap_apply_of_ne_of_ne hne_lo hne_hi]
  · have hab : a = b := by omega
    subst hab
    have hlen : (swapTwo W a a).length = 0 := by simp [swapTwo]
    have hprev' := hprev.castIdx (hk₂ := hk) (by omega)
    refine hprev'.congr fun u => by simp

/-! ### Part 2: Compiling arbitrary classical `GateCode` lists into `affineGateSet` layers -/

/-- Pure natural-number transposition `Equiv.swap a b k`. -/
@[expose] def swapNat (a b k : ℕ) : ℕ :=
  if k = a then b else if k = b then a else k

private theorem swapNat_eq_val {W a b : ℕ} (ha : a < W) (hb : b < W) (i : Fin W) :
    (Equiv.swap (⟨a, ha⟩ : Fin W) ⟨b, hb⟩ i).val = swapNat a b i.val := by
  dsimp only [swapNat]
  by_cases h1 : i.val = a
  · have hi : i = ⟨a, ha⟩ := Fin.ext h1; rw [hi]; simp
  · by_cases h2 : i.val = b
    · have hi : i = ⟨b, hb⟩ := Fin.ext h2
      have hne : b ≠ a := fun h => h1 (h2.trans h)
      rw [hi]; simp [hne]
    · have hne1 : i ≠ ⟨a, ha⟩ := fun h => h1 (congrArg Fin.val h)
      have hne2 : i ≠ ⟨b, hb⟩ := fun h => h2 (congrArg Fin.val h)
      simp [h1, h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Compile a single classical `GateCode` (`NOT`, `CNOT`, or `Toffoli`) on `W ≥ 3` wires into
foliated `affineGateSet` layers via `swapTwo` conjugation. -/
@[expose] def compileGateCode (W : ℕ) (gc : GateCode) : List LayerDesc :=
  match gc with
  | (false, t, []) => [mkLayer t 5 (W - 1 - t)]
  | (false, t, [c]) =>
    let t' := swapNat 0 c t
    swapTwo W 0 c ++ swapTwo W 1 t' ++ [mkLayer 0 6 (W - 2)] ++
      swapTwo W 1 t' ++ swapTwo W 0 c
  | (false, t, [c₁, c₂]) =>
    let c₂' := swapNat 0 c₁ c₂
    let t' := swapNat 0 c₁ t
    let t'' := swapNat 1 c₂' t'
    swapTwo W 0 c₁ ++ swapTwo W 1 c₂' ++ swapTwo W 2 t'' ++ [mkLayer 0 8 (W - 3)] ++
      swapTwo W 2 t'' ++ swapTwo W 1 c₂' ++ swapTwo W 0 c₁
  | _ => []

/-- Compile a list of classical `GateCode`s into foliated `affineGateSet` layers. -/
@[expose] def compileGateCodes (W : ℕ) (gs : List GateCode) : List LayerDesc :=
  gs.flatMap (compileGateCode W)

/-- Case decomposition for a well-formed classical `GateCode` (`NOT`, `CNOT`, or `Toffoli`). -/
private theorem classical_gateCode_cases {W : ℕ} {gc : GateCode}
    (h1 : gc.1 = false) (hwf : gc.WellFormed W) :
    (∃ t < W, gc = (false, t, [])) ∨
    (∃ t c, t < W ∧ c < W ∧ t ≠ c ∧ gc = (false, t, [c])) ∨
    (∃ t c₁ c₂, t < W ∧ c₁ < W ∧ c₂ < W ∧ t ≠ c₁ ∧ t ≠ c₂ ∧ c₁ ≠ c₂ ∧
      gc = (false, t, [c₁, c₂])) := by
  rcases gc with ⟨b, t, cs⟩
  dsimp only at h1; subst h1
  rcases hwf with ⟨hlen, hnd, hlt⟩
  have ht : t < W := hlt t (List.mem_cons_self ..)
  match cs with
  | [] => exact Or.inl ⟨t, ht, rfl⟩
  | [c] =>
    have hc : c < W := hlt c (by simp)
    have htc : t ≠ c := by simpa [List.nodup_cons] using hnd
    exact Or.inr (Or.inl ⟨t, c, ht, hc, htc, rfl⟩)
  | [c₁, c₂] =>
    have hc₁ : c₁ < W := hlt c₁ (by simp)
    have hc₂ : c₂ < W := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact Or.inr (Or.inr ⟨t, c₁, c₂, ht, hc₁, hc₂, hnd.1.1, hnd.1.2, hnd.2.1, rfl⟩)
  | _ :: _ :: _ :: _ => simp at hlen

/-- Length upper bound `(compileGateCode W gc).length ≤ 12 * W + 1` for well-formed classical
gates on `W ≥ 3` wires. -/
theorem compileGateCode_length_le {W : ℕ} (hW : 3 ≤ W) {gc : GateCode}
    (h1 : gc.1 = false) (hwf : gc.WellFormed W) :
    (compileGateCode W gc).length ≤ 12 * W + 1 := by
  rcases classical_gateCode_cases h1 hwf with
    ⟨t, ht, rfl⟩ | ⟨t, c, ht, hc, _, rfl⟩ | ⟨t, c₁, c₂, ht, hc₁, hc₂, _, _, _, rfl⟩
  · simp [compileGateCode]
  · have ht' : swapNat 0 c t < W := by unfold swapNat; split_ifs <;> omega
    simp only [compileGateCode, List.length_append, List.length_singleton]
    have h1 := swapTwo_length_le (W := W) (a := 0) (b := c) (by omega) hc
    have h2 := swapTwo_length_le (W := W) (a := 1) (b := swapNat 0 c t) (by omega) ht'
    omega
  · have hc₂' : swapNat 0 c₁ c₂ < W := by unfold swapNat; split_ifs <;> omega
    have ht' : swapNat 0 c₁ t < W := by unfold swapNat; split_ifs <;> omega
    have ht'' : swapNat 1 (swapNat 0 c₁ c₂) (swapNat 0 c₁ t) < W := by
      unfold swapNat; split_ifs <;> omega
    simp only [compileGateCode, List.length_append, List.length_singleton]
    have h1 := swapTwo_length_le (W := W) (a := 0) (b := c₁) (by omega) hc₁
    have h2 := swapTwo_length_le (W := W) (a := 1) (b := swapNat 0 c₁ c₂) (by omega) hc₂'
    have h3 := swapTwo_length_le (W := W) (a := 2)
      (b := swapNat 1 (swapNat 0 c₁ c₂) (swapNat 0 c₁ t)) (by omega) ht''
    omega

/-- Every layer of `compileGateCode W gc` (for well-formed classical `gc` on `W ≥ 3`) is a
width-preserving single-outcome affine layer (`g < 10`, `inWidth = outWidth = W`). -/
theorem compileGateCode_layers_spec {W : ℕ} (hW : 3 ≤ W) {gc : GateCode}
    (h1 : gc.1 = false) (hwf : gc.WellFormed W) :
    ∀ d ∈ compileGateCode W gc, IsAffineLayer d ∧ d.2.1 < 10 ∧
      layerInWidth d = W ∧ layerOutWidth d = W := by
  rcases classical_gateCode_cases h1 hwf with
    ⟨t, ht, rfl⟩ | ⟨t, c, ht, hc, _, rfl⟩ | ⟨t, c₁, c₂, ht, hc₁, hc₂, _, _, _, rfl⟩
  · intro d hd
    simp only [compileGateCode, List.mem_singleton] at hd
    subst hd
    refine ⟨isAffineLayer_mkLayer (by omega), by rw [mkLayer_gate]; omega, ?_, ?_⟩
    · simp only [layerInWidth_mkLayer, gateInWidth_five]; omega
    · simp only [layerOutWidth_mkLayer, gateOutWidth_five]; omega
  · have ht' : swapNat 0 c t < W := by unfold swapNat; split_ifs <;> omega
    intro d hd
    simp only [compileGateCode, List.mem_append, List.mem_singleton] at hd
    rcases hd with ((((h | h) | rfl) | h) | h)
    · exact swapTwo_layers_spec (by omega) hc d h
    · exact swapTwo_layers_spec (by omega) ht' d h
    · refine ⟨isAffineLayer_mkLayer (by omega), by rw [mkLayer_gate]; omega, ?_, ?_⟩
      · simp only [layerInWidth_mkLayer, gateInWidth_six]; omega
      · simp only [layerOutWidth_mkLayer, gateOutWidth_six]; omega
    · exact swapTwo_layers_spec (by omega) ht' d h
    · exact swapTwo_layers_spec (by omega) hc d h
  · have hc₂' : swapNat 0 c₁ c₂ < W := by unfold swapNat; split_ifs <;> omega
    have ht' : swapNat 0 c₁ t < W := by unfold swapNat; split_ifs <;> omega
    have ht'' : swapNat 1 (swapNat 0 c₁ c₂) (swapNat 0 c₁ t) < W := by
      unfold swapNat; split_ifs <;> omega
    intro d hd
    simp only [compileGateCode, List.mem_append, List.mem_singleton] at hd
    rcases hd with ((((((h | h) | h) | rfl) | h) | h) | h)
    · exact swapTwo_layers_spec (by omega) hc₁ d h
    · exact swapTwo_layers_spec (by omega) hc₂' d h
    · exact swapTwo_layers_spec (by omega) ht'' d h
    · refine ⟨isAffineLayer_mkLayer (by omega), by rw [mkLayer_gate]; omega, ?_, ?_⟩
      · simp only [layerInWidth_mkLayer, gateInWidth_eight]; omega
      · simp only [layerOutWidth_mkLayer, gateOutWidth_eight]; omega
    · exact swapTwo_layers_spec (by omega) ht'' d h
    · exact swapTwo_layers_spec (by omega) hc₂' d h
    · exact swapTwo_layers_spec (by omega) hc₁ d h

/-- Exact single-gate semantics: `compileGateCode W gc` transforms `f` to `f ∘ classicalStep gc`. -/
theorem RepresentsState.step_compileGateCode {ds : List LayerDesc}
    {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {W k : ℕ} (hW : 3 ≤ W) {gc : GateCode} (h1 : gc.1 = false) (hwf : gc.WellFormed W)
    (hk : k + (compileGateCode W gc).length ≤ ds.length)
    (hsub : ∀ j (hj : j < (compileGateCode W gc).length),
      ds[k + j]'(by omega) = (compileGateCode W gc)[j])
    {f : (Fin W → Bool) → ℝ}
    (hprev : RepresentsState hds z k (by omega) W f) :
    RepresentsState hds z (k + (compileGateCode W gc).length) hk W
      (fun u => f (classicalStep gc u)) := by
  rcases gc with ⟨b, t, cs⟩
  dsimp only at h1; subst h1
  rcases hwf with ⟨hlen, hnd, hlt⟩
  have ht : t < W := hlt t (List.mem_cons_self ..)
  match cs with
  | [] =>
    have hlen1 : (compileGateCode W (false, t, [])).length = 1 := rfl
    have hdk : ds[k]'(by omega) = mkLayer t 5 (W - 1 - t) := by
      have := hsub 0 (by omega)
      simpa [compileGateCode] using this
    exact (hprev.step_not (by omega) ht hdk).castIdx (hk₂ := hk) (by omega)
  | [c] =>
    have hc : c < W := hlt c (by simp)
    have hct : t ≠ c := by simpa using hnd
    let t' := swapNat 0 c t
    have ht' : t' < W := by dsimp only [t', swapNat]; split_ifs <;> omega
    have ht'_ne0 : t' ≠ 0 := by dsimp only [t', swapNat]; split_ifs <;> omega
    let L₁ := swapTwo W 0 c
    let L₂ := swapTwo W 1 t'
    let L₃ := [mkLayer 0 6 (W - 2)]
    have hL₁ : L₁.length = (swapTwo W 0 c).length := rfl
    have hL₂ : L₂.length = (swapTwo W 1 t').length := rfl
    have hcomp : compileGateCode W (false, t, [c]) = L₁ ++ L₂ ++ L₃ ++ L₂ ++ L₁ := rfl
    have hlen_eq : (compileGateCode W (false, t, [c])).length =
        L₁.length + L₂.length + 1 + L₂.length + L₁.length := by
      simp [hcomp, L₃]; omega
    have hsub1 : ∀ j (hj : j < L₁.length), ds[k + j]'(by omega) = L₁[j] := fun j hj => by
      rw [hsub j (by omega)]
      simp [hcomp, List.getElem_append_left, hj]
    have hsub2 : ∀ j (hj : j < L₂.length), ds[k + L₁.length + j]'(by omega) = L₂[j] :=
      fun j hj => by
        have hget : ds[k + L₁.length + j]'(by omega) = ds[k + (L₁.length + j)]'(by omega) :=
          getElem_idx_congr ds _ _ (by omega)
        rw [hget, hsub (L₁.length + j) (by omega)]
        simp [hcomp, List.getElem_append_left, List.getElem_append_right, hj]
    have hsub3 : ds[k + L₁.length + L₂.length]'(by omega) = mkLayer 0 6 (W - 2) := by
      have hget : ds[k + L₁.length + L₂.length]'(by omega) =
          ds[k + (L₁.length + L₂.length)]'(by omega) := getElem_idx_congr ds _ _ (by omega)
      rw [hget, hsub (L₁.length + L₂.length) (by omega)]
      simp [hcomp, L₃, List.getElem_append_right]
    have hsub4 : ∀ j (hj : j < L₂.length),
        ds[k + L₁.length + L₂.length + 1 + j]'(by omega) = L₂[j] := fun j hj => by
      have hget : ds[k + L₁.length + L₂.length + 1 + j]'(by omega) =
          ds[k + (L₁.length + L₂.length + 1 + j)]'(by omega) := getElem_idx_congr ds _ _ (by omega)
      rw [hget, hsub (L₁.length + L₂.length + 1 + j) (by omega)]
      have hge : (L₁ ++ L₂ ++ L₃).length ≤ L₁.length + L₂.length + 1 + j := by simp [L₃]; omega
      have hlt' : L₁.length + L₂.length + 1 + j < (L₁ ++ L₂ ++ L₃ ++ L₂).length := by
        simp [L₃]; omega
      simp only [hcomp, List.getElem_append_left hlt', List.getElem_append_right hge,
        List.length_append, List.length_singleton, L₃]
      congr 1; omega
    have hsub5 : ∀ j (hj : j < L₁.length),
        ds[k + L₁.length + L₂.length + 1 + L₂.length + j]'(by omega) = L₁[j] := fun j hj => by
      have hget : ds[k + L₁.length + L₂.length + 1 + L₂.length + j]'(by omega) =
          ds[k + (L₁.length + L₂.length + 1 + L₂.length + j)]'(by omega) :=
        getElem_idx_congr ds _ _ (by omega)
      rw [hget, hsub (L₁.length + L₂.length + 1 + L₂.length + j) (by omega)]
      have hge : (L₁ ++ L₂ ++ L₃ ++ L₂).length ≤ L₁.length + L₂.length + 1 + L₂.length + j := by
        simp [L₃]; omega
      simp only [hcomp, List.getElem_append_right hge, List.length_append, List.length_singleton,
        L₃]
      congr 1; omega
    have hs1 := hprev.step_swapTwo (a := 0) (b := c) (by omega) hc (by omega) hsub1
    have hs2 := hs1.step_swapTwo (a := 1) (b := t') (by omega) ht' (by omega) hsub2
    have hs3 := hs2.step_cnot01 (k := k + L₁.length + L₂.length) (by omega) (by omega) hsub3
    have hs4 := hs3.step_swapTwo (a := 1) (b := t') (by omega) ht' (by omega) hsub4
    have hs5 := hs4.step_swapTwo (a := 0) (b := c) (by omega) hc (by omega) hsub5
    have hs5' := hs5.castIdx (hk₂ := hk) (by omega)
    refine hs5'.congr fun u => congrArg f (funext fun i => ?_)
    let s₁ : Equiv.Perm (Fin W) := Equiv.swap ⟨0, by omega⟩ ⟨c, hc⟩
    let s₂ : Equiv.Perm (Fin W) := Equiv.swap ⟨1, by omega⟩ ⟨t', ht'⟩
    have ht'_fin : s₁ ⟨t, ht⟩ = ⟨t', ht'⟩ := Fin.ext (swapNat_eq_val (by omega) hc ⟨t, ht⟩)
    have hs₂_0 : s₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        (fun h => ht'_ne0 (congrArg Fin.val h).symm)
    have hτ_t : s₂ (s₁ ⟨t, ht⟩) = ⟨1, by omega⟩ := by
      rw [ht'_fin, Equiv.swap_apply_right]
    change classicalStep (false, 1, [0]) ((u ∘ s₁) ∘ s₂) (s₂ (s₁ i)) =
      classicalStep (false, t, [c]) u i
    dsimp only [classicalStep, target_mk, controls_mk]
    have h1lt : 1 < W := by omega
    simp only [h1lt, ht, ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true,
      readBit_of_lt _ (by omega : 0 < W), readBit_of_lt _ hc]
    by_cases hit : i = ⟨t, ht⟩
    · subst hit
      rw [hτ_t, Function.update_self, Function.update_self]
      dsimp only [Function.comp_apply]
      have h0_inv : s₁ (s₂ ⟨0, by omega⟩) = ⟨c, hc⟩ := by
        rw [hs₂_0, Equiv.swap_apply_left]
      have h1_inv : s₁ (s₂ ⟨1, h1lt⟩) = ⟨t, ht⟩ := by
        rw [Equiv.swap_apply_left, ← ht'_fin, Equiv.swap_apply_self]
      rw [h0_inv, h1_inv]
    · have hne1 : s₂ (s₁ i) ≠ ⟨1, h1lt⟩ := fun h =>
        hit (s₁.injective (s₂.injective (h.trans hτ_t.symm)))
      rw [Function.update_of_ne hne1, Function.update_of_ne hit]
      dsimp only [Function.comp_apply]
      rw [Equiv.swap_apply_self, Equiv.swap_apply_self]
  | [c₁, c₂] =>
    have hc₁ : c₁ < W := hlt c₁ (by simp)
    have hc₂ : c₂ < W := hlt c₂ (by simp)
    have hnd_all : t ≠ c₁ ∧ t ≠ c₂ ∧ c₁ ≠ c₂ := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, not_or] at hnd
      exact ⟨hnd.1.1, hnd.1.2, hnd.2.1⟩
    let c₂' := swapNat 0 c₁ c₂
    let t' := swapNat 0 c₁ t
    let t'' := swapNat 1 c₂' t'
    have hc₂' : c₂' < W := by dsimp only [c₂', swapNat]; split_ifs <;> omega
    have ht' : t' < W := by dsimp only [t', swapNat]; split_ifs <;> omega
    have ht'' : t'' < W := by dsimp only [t'', swapNat]; split_ifs <;> omega
    have hc₂'_ne0 : c₂' ≠ 0 := by dsimp only [c₂', swapNat]; split_ifs <;> omega
    have ht'_ne0 : t' ≠ 0 := by dsimp only [t', swapNat]; split_ifs <;> omega
    have ht'_ne_c₂' : t' ≠ c₂' := by dsimp only [t', c₂', swapNat]; split_ifs <;> omega
    have ht''_ne0 : t'' ≠ 0 := by dsimp only [t'', swapNat]; split_ifs <;> omega
    have ht''_ne1 : t'' ≠ 1 := by dsimp only [t'', swapNat]; split_ifs <;> omega
    let L₁ := swapTwo W 0 c₁
    let L₂ := swapTwo W 1 c₂'
    let L₃ := swapTwo W 2 t''
    let L₄ := [mkLayer 0 8 (W - 3)]
    have hL₁ : L₁.length = (swapTwo W 0 c₁).length := rfl
    have hL₂ : L₂.length = (swapTwo W 1 c₂').length := rfl
    have hL₃ : L₃.length = (swapTwo W 2 t'').length := rfl
    have hcomp : compileGateCode W (false, t, [c₁, c₂]) =
        L₁ ++ L₂ ++ L₃ ++ L₄ ++ L₃ ++ L₂ ++ L₁ := rfl
    have hlen_eq : (compileGateCode W (false, t, [c₁, c₂])).length =
        L₁.length + L₂.length + L₃.length + 1 + L₃.length + L₂.length + L₁.length := by
      simp [hcomp, L₄]; omega
    have hsub1 : ∀ j (hj : j < L₁.length), ds[k + j]'(by omega) = L₁[j] := fun j hj => by
      rw [hsub j (by omega)]
      simp [hcomp, List.getElem_append_left, hj]
    have hsub2 : ∀ j (hj : j < L₂.length), ds[k + L₁.length + j]'(by omega) = L₂[j] :=
      fun j hj => by
        have hget : ds[k + L₁.length + j]'(by omega) = ds[k + (L₁.length + j)]'(by omega) :=
          getElem_idx_congr ds _ _ (by omega)
        rw [hget, hsub (L₁.length + j) (by omega)]
        simp [hcomp, List.getElem_append_left, List.getElem_append_right, hj]
    have hsub3 : ∀ j (hj : j < L₃.length),
        ds[k + L₁.length + L₂.length + j]'(by omega) = L₃[j] := fun j hj => by
      have hget : ds[k + L₁.length + L₂.length + j]'(by omega) =
          ds[k + (L₁.length + L₂.length + j)]'(by omega) := getElem_idx_congr ds _ _ (by omega)
      rw [hget, hsub (L₁.length + L₂.length + j) (by omega)]
      have hge : (L₁ ++ L₂).length ≤ L₁.length + L₂.length + j := by simp
      have hlt' : L₁.length + L₂.length + j < (L₁ ++ L₂ ++ L₃).length := by simp; omega
      simp only [hcomp, List.getElem_append_left (by simp; omega : L₁.length + L₂.length + j <
          (L₁ ++ L₂ ++ L₃ ++ L₄ ++ L₃ ++ L₂).length),
        List.getElem_append_left (by simp; omega : L₁.length + L₂.length + j <
          (L₁ ++ L₂ ++ L₃ ++ L₄ ++ L₃).length),
        List.getElem_append_left (by simp; omega : L₁.length + L₂.length + j <
          (L₁ ++ L₂ ++ L₃ ++ L₄).length),
        List.getElem_append_left hlt', List.getElem_append_right hge, List.length_append]
      congr 1; omega
    have hsub4 : ds[k + L₁.length + L₂.length + L₃.length]'(by omega) = mkLayer 0 8 (W - 3) := by
      have hget : ds[k + L₁.length + L₂.length + L₃.length]'(by omega) =
          ds[k + (L₁.length + L₂.length + L₃.length)]'(by omega) :=
        getElem_idx_congr ds _ _ (by omega)
      rw [hget, hsub (L₁.length + L₂.length + L₃.length) (by omega)]
      have hge : (L₁ ++ L₂ ++ L₃).length ≤ L₁.length + L₂.length + L₃.length := by simp; omega
      simp only [hcomp,
        List.getElem_append_left (by simp [L₄]; omega :
          L₁.length + L₂.length + L₃.length < (L₁ ++ L₂ ++ L₃ ++ L₄ ++ L₃ ++ L₂).length),
        List.getElem_append_left (by simp [L₄]; omega :
          L₁.length + L₂.length + L₃.length < (L₁ ++ L₂ ++ L₃ ++ L₄ ++ L₃).length),
        List.getElem_append_left (by simp [L₄]; omega :
          L₁.length + L₂.length + L₃.length < (L₁ ++ L₂ ++ L₃ ++ L₄).length),
        List.getElem_append_right hge, List.length_append, Nat.sub_self, L₄,
        List.getElem_singleton]
    have hsub5 : ∀ j (hj : j < L₃.length),
        ds[k + L₁.length + L₂.length + L₃.length + 1 + j]'(by omega) = L₃[j] := fun j hj => by
      have hget : ds[k + L₁.length + L₂.length + L₃.length + 1 + j]'(by omega) =
          ds[k + (L₁.length + L₂.length + L₃.length + 1 + j)]'(by omega) :=
        getElem_idx_congr ds _ _ (by omega)
      rw [hget, hsub (L₁.length + L₂.length + L₃.length + 1 + j) (by omega)]
      have hge : (L₁ ++ L₂ ++ L₃ ++ L₄).length ≤ L₁.length + L₂.length + L₃.length + 1 + j := by
        simp [L₄]; omega
      simp only [hcomp,
        List.getElem_append_left (by simp [L₄]; omega :
          L₁.length + L₂.length + L₃.length + 1 + j <
            (L₁ ++ L₂ ++ L₃ ++ L₄ ++ L₃ ++ L₂).length),
        List.getElem_append_left (by simp [L₄]; omega :
          L₁.length + L₂.length + L₃.length + 1 + j <
            (L₁ ++ L₂ ++ L₃ ++ L₄ ++ L₃).length),
        List.getElem_append_right hge, List.length_append, List.length_singleton, L₄]
      congr 1; omega
    have hsub6 : ∀ j (hj : j < L₂.length),
        ds[k + L₁.length + L₂.length + L₃.length + 1 + L₃.length + j]'(by omega) = L₂[j] :=
      fun j hj => by
        have hget : ds[k + L₁.length + L₂.length + L₃.length + 1 + L₃.length + j]'(by omega) =
            ds[k + (L₁.length + L₂.length + L₃.length + 1 + L₃.length + j)]'(by omega) :=
          getElem_idx_congr ds _ _ (by omega)
        rw [hget, hsub (L₁.length + L₂.length + L₃.length + 1 + L₃.length + j) (by omega)]
        have hge : (L₁ ++ L₂ ++ L₃ ++ L₄ ++ L₃).length ≤
            L₁.length + L₂.length + L₃.length + 1 + L₃.length + j := by simp [L₄]; omega
        simp only [hcomp,
          List.getElem_append_left (by simp [L₄]; omega :
            L₁.length + L₂.length + L₃.length + 1 + L₃.length + j <
              (L₁ ++ L₂ ++ L₃ ++ L₄ ++ L₃ ++ L₂).length),
          List.getElem_append_right hge, List.length_append, List.length_singleton, L₄]
        congr 1; omega
    have hsub7 : ∀ j (hj : j < L₁.length),
        ds[k + L₁.length + L₂.length + L₃.length + 1 + L₃.length + L₂.length + j]'(by omega) =
          L₁[j] := fun j hj => by
      have hget : ds[k + L₁.length + L₂.length + L₃.length + 1 + L₃.length + L₂.length + j]'(
          by omega) =
          ds[k + (L₁.length + L₂.length + L₃.length + 1 + L₃.length + L₂.length + j)]'(
          by omega) := getElem_idx_congr ds _ _ (by omega)
      rw [hget, hsub (L₁.length + L₂.length + L₃.length + 1 + L₃.length + L₂.length + j) (by omega)]
      have hge : (L₁ ++ L₂ ++ L₃ ++ L₄ ++ L₃ ++ L₂).length ≤
          L₁.length + L₂.length + L₃.length + 1 + L₃.length + L₂.length + j := by simp [L₄]; omega
      simp only [hcomp, List.getElem_append_right hge, List.length_append, List.length_singleton,
        L₄]
      congr 1; omega
    have hs1 := hprev.step_swapTwo (a := 0) (b := c₁) (by omega) hc₁ (by omega) hsub1
    have hs2 := hs1.step_swapTwo (a := 1) (b := c₂') (by omega) hc₂' (by omega) hsub2
    have hs3 := hs2.step_swapTwo (a := 2) (b := t'') (by omega) ht'' (by omega) hsub3
    have hs4 := hs3.step_toffoli012 (k := k + L₁.length + L₂.length + L₃.length)
      (by omega) hW hsub4
    have hs5 := hs4.step_swapTwo (a := 2) (b := t'') (by omega) ht'' (by omega) hsub5
    have hs6 := hs5.step_swapTwo (a := 1) (b := c₂') (by omega) hc₂' (by omega) hsub6
    have hs7 := hs6.step_swapTwo (a := 0) (b := c₁) (by omega) hc₁ (by omega) hsub7
    have hs7' := hs7.castIdx (hk₂ := hk) (by omega)
    refine hs7'.congr fun u => congrArg f (funext fun i => ?_)
    let s₁ : Equiv.Perm (Fin W) := Equiv.swap ⟨0, by omega⟩ ⟨c₁, hc₁⟩
    let s₂ : Equiv.Perm (Fin W) := Equiv.swap ⟨1, by omega⟩ ⟨c₂', hc₂'⟩
    let s₃ : Equiv.Perm (Fin W) := Equiv.swap ⟨2, by omega⟩ ⟨t'', ht''⟩
    have hc₂'_fin : s₁ ⟨c₂, hc₂⟩ = ⟨c₂', hc₂'⟩ := Fin.ext (swapNat_eq_val (by omega) hc₁ ⟨c₂, hc₂⟩)
    have ht'_fin : s₁ ⟨t, ht⟩ = ⟨t', ht'⟩ := Fin.ext (swapNat_eq_val (by omega) hc₁ ⟨t, ht⟩)
    have ht''_fin : s₂ ⟨t', ht'⟩ = ⟨t'', ht''⟩ := Fin.ext (swapNat_eq_val (by omega) hc₂' ⟨t', ht'⟩)
    have hs₂_0 : s₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        (fun h => hc₂'_ne0 (congrArg Fin.val h).symm)
    have hs₃_0 : s₃ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        (fun h => ht''_ne0 (congrArg Fin.val h).symm)
    have hs₃_1 : s₃ ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        (fun h => ht''_ne1 (congrArg Fin.val h).symm)
    have hτ_t : s₃ (s₂ (s₁ ⟨t, ht⟩)) = ⟨2, by omega⟩ := by
      rw [ht'_fin, ht''_fin, Equiv.swap_apply_right]
    change classicalStep (false, 2, [0, 1]) (((u ∘ s₁) ∘ s₂) ∘ s₃) (s₃ (s₂ (s₁ i))) =
      classicalStep (false, t, [c₁, c₂]) u i
    dsimp only [classicalStep, target_mk, controls_mk]
    have h2lt : 2 < W := by omega
    simp only [h2lt, ht, ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true,
      readBit_of_lt _ (by omega : 0 < W), readBit_of_lt _ (by omega : 1 < W),
      readBit_of_lt _ hc₁, readBit_of_lt _ hc₂]
    by_cases hit : i = ⟨t, ht⟩
    · subst hit
      rw [hτ_t, Function.update_self, Function.update_self]
      dsimp only [Function.comp_apply]
      have h0_inv : s₁ (s₂ (s₃ ⟨0, by omega⟩)) = ⟨c₁, hc₁⟩ := by
        rw [hs₃_0, hs₂_0, Equiv.swap_apply_left]
      have h1_inv : s₁ (s₂ (s₃ ⟨1, by omega⟩)) = ⟨c₂, hc₂⟩ := by
        rw [hs₃_1, Equiv.swap_apply_left, ← hc₂'_fin, Equiv.swap_apply_self]
      have h2_inv : s₁ (s₂ (s₃ ⟨2, h2lt⟩)) = ⟨t, ht⟩ := by
        rw [Equiv.swap_apply_left, ← ht''_fin, Equiv.swap_apply_self, ← ht'_fin,
          Equiv.swap_apply_self]
      rw [h0_inv, h1_inv, h2_inv]
    · have hne2 : s₃ (s₂ (s₁ i)) ≠ ⟨2, h2lt⟩ := fun h =>
        hit (s₁.injective (s₂.injective (s₃.injective (h.trans hτ_t.symm))))
      rw [Function.update_of_ne hne2, Function.update_of_ne hit]
      dsimp only [Function.comp_apply]
      rw [Equiv.swap_apply_self, Equiv.swap_apply_self, Equiv.swap_apply_self]
  | _ :: _ :: _ :: _ => simp at hlen

/-- Exact list-level semantics: `compileGateCodes W gs` transforms `f` to
`f ∘ GateCode.classicalUnrun gs`. -/
theorem RepresentsState.step_compileGateCodes {ds : List LayerDesc}
    {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {W k : ℕ} (hW : 3 ≤ W) {gs : List GateCode} (hcls : IsClassical W gs)
    (hk : k + (compileGateCodes W gs).length ≤ ds.length)
    (hsub : ∀ j (hj : j < (compileGateCodes W gs).length),
      ds[k + j]'(by omega) = (compileGateCodes W gs)[j])
    {f : (Fin W → Bool) → ℝ}
    (hprev : RepresentsState hds z k (by omega) W f) :
    RepresentsState hds z (k + (compileGateCodes W gs).length) hk W
      (fun u => f (classicalUnrun gs u)) := by
  induction gs generalizing k f with
  | nil =>
    simpa [compileGateCodes] using hprev
  | cons gc gs ih =>
    obtain ⟨⟨h1, hwf⟩, hcls'⟩ := IsClassical.cons.mp hcls
    have hcomp : compileGateCodes W (gc :: gs) =
        compileGateCode W gc ++ compileGateCodes W gs := by
      simp [compileGateCodes]
    have hlen : (compileGateCodes W (gc :: gs)).length =
        (compileGateCode W gc).length + (compileGateCodes W gs).length := by
      rw [hcomp, List.length_append]
    have hsub1 : ∀ j (hj : j < (compileGateCode W gc).length),
        ds[k + j]'(by omega) = (compileGateCode W gc)[j] := fun j hj => by
      rw [hsub j (by omega)]
      simp only [hcomp, List.getElem_append_left hj]
    have hsub2 : ∀ j (hj : j < (compileGateCodes W gs).length),
        ds[k + (compileGateCode W gc).length + j]'(by omega) = (compileGateCodes W gs)[j] :=
      fun j hj => by
        have hget : ds[k + (compileGateCode W gc).length + j]'(by omega) =
            ds[k + ((compileGateCode W gc).length + j)]'(by omega) :=
          getElem_idx_congr ds _ _ (by omega)
        rw [hget, hsub ((compileGateCode W gc).length + j) (by omega)]
        simp only [hcomp,
          List.getElem_append_right (Nat.le_add_right _ _ : (compileGateCode W gc).length ≤ _),
          Nat.add_sub_cancel_left]
    have hs1 := hprev.step_compileGateCode hW h1 hwf (by omega) hsub1
    have hs2 := ih hcls' (by omega) hsub2 hs1
    have hs2' := hs2.castIdx (hk₂ := hk) (by omega)
    refine hs2'.congr fun u => by simp [classicalUnrun_cons]

/-- Length upper bound for `compileGateCodes W gs`. -/
theorem compileGateCodes_length_le {W : ℕ} (hW : 3 ≤ W) {gs : List GateCode}
    (hcls : IsClassical W gs) :
    (compileGateCodes W gs).length ≤ gs.length * (12 * W + 1) := by
  induction gs with
  | nil => simp [compileGateCodes]
  | cons gc gs ih =>
    obtain ⟨⟨h1, hwf⟩, hcls'⟩ := IsClassical.cons.mp hcls
    simp only [compileGateCodes, List.flatMap_cons, List.length_append, List.length_cons]
    have hgc := compileGateCode_length_le hW h1 hwf
    have hgs := ih hcls'
    calc
      (compileGateCode W gc).length + (gs.flatMap (compileGateCode W)).length
        ≤ (12 * W + 1) + gs.length * (12 * W + 1) := Nat.add_le_add hgc hgs
      _ = (gs.length + 1) * (12 * W + 1) := by ring

/-- Every layer of `compileGateCodes W gs` is a width-preserving single-outcome affine layer. -/
theorem compileGateCodes_layers_spec {W : ℕ} (hW : 3 ≤ W) {gs : List GateCode}
    (hcls : IsClassical W gs) :
    ∀ d ∈ compileGateCodes W gs, IsAffineLayer d ∧ d.2.1 < 10 ∧
      layerInWidth d = W ∧ layerOutWidth d = W := by
  intro d hd
  rcases List.mem_flatMap.mp hd with ⟨gc, hgc, hd'⟩
  have h12 := hcls gc hgc
  exact compileGateCode_layers_spec hW h12.1 h12.2 d hd'

/-! ### Part 3: Polynomial-time computability of `mkLayer`, `swapTwo`, and `compileGateCodes` -/

/-- `mkLayer` is computable in polynomial time (unary wire counts and gate index). -/
theorem computableInPolyTime_mkLayer {γ : Type} {enc : γ ↪ List Bool}
    {L g R : γ → ℕ}
    (hL : ComputableInPolyTime L enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary) :
    ComputableInPolyTime (fun c => mkLayer (L c) (g c) (R c)) enc encLayerDesc := by
  have hrepL : ComputableInPolyTime (fun c => List.replicate (L c) 0) enc (encList encUnary) :=
    ComputableInPolyTime.replicate hL (ComputableInPolyTime.const 0)
  have hrepR : ComputableInPolyTime (fun c => List.replicate (R c) 0) enc (encList encUnary) :=
    ComputableInPolyTime.replicate hR (ComputableInPolyTime.const 0)
  exact (computableInPolyTime_layerDesc hrepL hg hrepR).of_enc_eq fun c =>
    congrArg encLayerDesc (Prod.ext (mkLayer_fst _ _ _).symm
      (Prod.ext (mkLayer_gate _ _ _).symm (mkLayer_right _ _ _).symm))

/-- `swapTwo` is computable in polynomial time. -/
theorem computableInPolyTime_swapTwo {γ : Type} {enc : γ ↪ List Bool}
    {W a b : γ → ℕ}
    (hW : ComputableInPolyTime W enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun c => swapTwo (W c) (a c) (b c)) enc (encList encLayerDesc) := by
  have hlo : ComputableInPolyTime (fun c => min (a c) (b c)) enc encUnary := by fun_prop
  have hhi : ComputableInPolyTime (fun c => max (a c) (b c)) enc encUnary := by fun_prop
  have hcond : ComputableInPolyTime (fun c => decide (min (a c) (b c) < max (a c) (b c)))
      enc encBool :=
    computableInPolyTime_unary_lt' hlo hhi
  have hpart1 : ComputableInPolyTime
      (fun c => (List.range (max (a c) (b c) - min (a c) (b c))).map
        fun k => mkLayer (min (a c) (b c) + k) 7 (W c - 2 - (min (a c) (b c) + k)))
      enc (encList encLayerDesc) := by
    refine computableInPolyTime_map_range (n := fun c => max (a c) (b c) - min (a c) (b c))
      (f := fun p : γ × ℕ =>
        mkLayer (min (a p.1) (b p.1) + p.2) 7 (W p.1 - 2 - (min (a p.1) (b p.1) + p.2)))
      (by fun_prop) ?_
    exact computableInPolyTime_mkLayer (by fun_prop) (ComputableInPolyTime.const 7) (by fun_prop)
  have hpart2 : ComputableInPolyTime
      (fun c => (List.range (max (a c) (b c) - min (a c) (b c) - 1)).map
        fun k => mkLayer (max (a c) (b c) - 2 - k) 7 (W c - 2 - (max (a c) (b c) - 2 - k)))
      enc (encList encLayerDesc) := by
    refine computableInPolyTime_map_range (n := fun c => max (a c) (b c) - min (a c) (b c) - 1)
      (f := fun p : γ × ℕ =>
        mkLayer (max (a p.1) (b p.1) - 2 - p.2) 7 (W p.1 - 2 - (max (a p.1) (b p.1) - 2 - p.2)))
      (by fun_prop) ?_
    exact computableInPolyTime_mkLayer (by fun_prop) (ComputableInPolyTime.const 7) (by fun_prop)
  have happ : ComputableInPolyTime
      (fun c =>
        (List.range (max (a c) (b c) - min (a c) (b c))).map
          (fun k => mkLayer (min (a c) (b c) + k) 7 (W c - 2 - (min (a c) (b c) + k))) ++
        (List.range (max (a c) (b c) - min (a c) (b c) - 1)).map
          (fun k => mkLayer (max (a c) (b c) - 2 - k) 7 (W c - 2 - (max (a c) (b c) - 2 - k))))
      enc (encList encLayerDesc) :=
    (ComputableInPolyTime.listAppend encLayerDesc).comp (ComputableInPolyTime.pair hpart1 hpart2)
  have hite := ComputableInPolyTime.ite hcond happ
    (ComputableInPolyTime.const ([] : List LayerDesc))
  exact hite.of_enc_eq fun c => by
    unfold swapTwo
    by_cases h : min (a c) (b c) < max (a c) (b c) <;> simp [h]

/-- Pure `if`-based reformulation of `compileGateCode` for polynomial-time compilation. -/
private theorem compileGateCode_eq_ite (W : ℕ) (gc : GateCode) :
    compileGateCode W gc =
      if gc.1 = false then
        if gc.2.2.length = 0 then
          [mkLayer gc.2.1 5 (W - 1 - gc.2.1)]
        else if gc.2.2.length = 1 then
          let c := gc.2.2.getD 0 0
          let t' := swapNat 0 c gc.2.1
          swapTwo W 0 c ++ swapTwo W 1 t' ++ [mkLayer 0 6 (W - 2)] ++
            swapTwo W 1 t' ++ swapTwo W 0 c
        else if gc.2.2.length = 2 then
          let c₁ := gc.2.2.getD 0 0
          let c₂ := gc.2.2.getD 1 0
          let c₂' := swapNat 0 c₁ c₂
          let t' := swapNat 0 c₁ gc.2.1
          let t'' := swapNat 1 c₂' t'
          swapTwo W 0 c₁ ++ swapTwo W 1 c₂' ++ swapTwo W 2 t'' ++ [mkLayer 0 8 (W - 3)] ++
            swapTwo W 2 t'' ++ swapTwo W 1 c₂' ++ swapTwo W 0 c₁
        else []
      else [] := by
  rcases gc with ⟨b, t, cs⟩
  cases b with
  | true => simp [compileGateCode]
  | false =>
    match cs with
    | [] => simp [compileGateCode]
    | [c] => simp [compileGateCode]
    | [c₁, c₂] => simp [compileGateCode]
    | _ :: _ :: _ :: _ => simp [compileGateCode]

/-- `compileGateCode` is computable in polynomial time. -/
theorem computableInPolyTime_compileGateCode {γ : Type} {enc : γ ↪ List Bool}
    {W : γ → ℕ} {gc : γ → GateCode}
    (hW : ComputableInPolyTime W enc encUnary)
    (hgc : ComputableInPolyTime gc enc encGateCode) :
    ComputableInPolyTime (fun c => compileGateCode (W c) (gc c)) enc (encList encLayerDesc) := by
  have hb : ComputableInPolyTime (fun c => (gc c).1) enc encBool := by fun_prop
  have ht : ComputableInPolyTime (fun c => (gc c).2.1) enc encUnary := by fun_prop
  have hcs : ComputableInPolyTime (fun c => (gc c).2.2) enc (encList encUnary) := by fun_prop
  have hlen : ComputableInPolyTime (fun c => (gc c).2.2.length) enc encUnary := by fun_prop
  have hc0 : ComputableInPolyTime (fun c => (gc c).2.2.getD 0 0) enc encUnary :=
    ComputableInPolyTime.listGetDWithInput hcs (ComputableInPolyTime.const 0) 0
  have hc1 : ComputableInPolyTime (fun c => (gc c).2.2.getD 1 0) enc encUnary :=
    ComputableInPolyTime.listGetDWithInput hcs (ComputableInPolyTime.const 1) 0
  have hswapNat : ∀ {a b k : γ → ℕ},
      ComputableInPolyTime a enc encUnary →
      ComputableInPolyTime b enc encUnary →
      ComputableInPolyTime k enc encUnary →
      ComputableInPolyTime (fun c => swapNat (a c) (b c) (k c)) enc encUnary := by
    intro a b k ha' hb' hk'
    unfold swapNat
    fun_prop
  have ht' : ComputableInPolyTime (fun c => swapNat 0 ((gc c).2.2.getD 0 0) (gc c).2.1)
      enc encUnary := hswapNat (ComputableInPolyTime.const 0) hc0 ht
  have hc2' : ComputableInPolyTime
      (fun c => swapNat 0 ((gc c).2.2.getD 0 0) ((gc c).2.2.getD 1 0)) enc encUnary :=
    hswapNat (ComputableInPolyTime.const 0) hc0 hc1
  have ht'' : ComputableInPolyTime
      (fun c => swapNat 1 (swapNat 0 ((gc c).2.2.getD 0 0) ((gc c).2.2.getD 1 0))
        (swapNat 0 ((gc c).2.2.getD 0 0) (gc c).2.1)) enc encUnary :=
    hswapNat (ComputableInPolyTime.const 1) hc2' ht'
  have hsing : ∀ {f : γ → LayerDesc},
      ComputableInPolyTime f enc encLayerDesc →
      ComputableInPolyTime (fun c => [f c]) enc (encList encLayerDesc) := fun hf =>
    ComputableInPolyTime.replicate (ComputableInPolyTime.const 1) hf
  have happ : ∀ {f₁ f₂ : γ → List LayerDesc},
      ComputableInPolyTime f₁ enc (encList encLayerDesc) →
      ComputableInPolyTime f₂ enc (encList encLayerDesc) →
      ComputableInPolyTime (fun c => f₁ c ++ f₂ c) enc (encList encLayerDesc) := fun h1 h2 =>
    (ComputableInPolyTime.listAppend encLayerDesc).comp (ComputableInPolyTime.pair h1 h2)
  have hbr0 : ComputableInPolyTime (fun c => [mkLayer (gc c).2.1 5 (W c - 1 - (gc c).2.1)])
      enc (encList encLayerDesc) :=
    hsing (computableInPolyTime_mkLayer ht (ComputableInPolyTime.const 5) (by fun_prop))
  have hsw0c : ComputableInPolyTime (fun c => swapTwo (W c) 0 ((gc c).2.2.getD 0 0))
      enc (encList encLayerDesc) :=
    computableInPolyTime_swapTwo hW (ComputableInPolyTime.const 0) hc0
  have hsw1t' : ComputableInPolyTime
      (fun c => swapTwo (W c) 1 (swapNat 0 ((gc c).2.2.getD 0 0) (gc c).2.1))
      enc (encList encLayerDesc) :=
    computableInPolyTime_swapTwo hW (ComputableInPolyTime.const 1) ht'
  have hbr1 : ComputableInPolyTime
      (fun c =>
        swapTwo (W c) 0 ((gc c).2.2.getD 0 0) ++
        swapTwo (W c) 1 (swapNat 0 ((gc c).2.2.getD 0 0) (gc c).2.1) ++
        [mkLayer 0 6 (W c - 2)] ++
        swapTwo (W c) 1 (swapNat 0 ((gc c).2.2.getD 0 0) (gc c).2.1) ++
        swapTwo (W c) 0 ((gc c).2.2.getD 0 0)) enc (encList encLayerDesc) :=
    happ (happ (happ (happ hsw0c hsw1t')
      (hsing (computableInPolyTime_mkLayer (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.const 6) (by fun_prop)))) hsw1t') hsw0c
  have hsw1c2 : ComputableInPolyTime
      (fun c => swapTwo (W c) 1 (swapNat 0 ((gc c).2.2.getD 0 0) ((gc c).2.2.getD 1 0)))
      enc (encList encLayerDesc) :=
    computableInPolyTime_swapTwo hW (ComputableInPolyTime.const 1) hc2'
  have hsw2t'' : ComputableInPolyTime
      (fun c => swapTwo (W c) 2
        (swapNat 1 (swapNat 0 ((gc c).2.2.getD 0 0) ((gc c).2.2.getD 1 0))
          (swapNat 0 ((gc c).2.2.getD 0 0) (gc c).2.1))) enc (encList encLayerDesc) :=
    computableInPolyTime_swapTwo hW (ComputableInPolyTime.const 2) ht''
  have hbr2 : ComputableInPolyTime
      (fun c =>
        swapTwo (W c) 0 ((gc c).2.2.getD 0 0) ++
        swapTwo (W c) 1 (swapNat 0 ((gc c).2.2.getD 0 0) ((gc c).2.2.getD 1 0)) ++
        swapTwo (W c) 2
          (swapNat 1 (swapNat 0 ((gc c).2.2.getD 0 0) ((gc c).2.2.getD 1 0))
            (swapNat 0 ((gc c).2.2.getD 0 0) (gc c).2.1)) ++
        [mkLayer 0 8 (W c - 3)] ++
        swapTwo (W c) 2
          (swapNat 1 (swapNat 0 ((gc c).2.2.getD 0 0) ((gc c).2.2.getD 1 0))
            (swapNat 0 ((gc c).2.2.getD 0 0) (gc c).2.1)) ++
        swapTwo (W c) 1 (swapNat 0 ((gc c).2.2.getD 0 0) ((gc c).2.2.getD 1 0)) ++
        swapTwo (W c) 0 ((gc c).2.2.getD 0 0)) enc (encList encLayerDesc) :=
    happ (happ (happ (happ (happ (happ hsw0c hsw1c2) hsw2t'')
      (hsing (computableInPolyTime_mkLayer (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.const 8) (by fun_prop)))) hsw2t'') hsw1c2) hsw0c
  have hnil : ComputableInPolyTime (fun _ : γ => ([] : List LayerDesc))
      enc (encList encLayerDesc) := ComputableInPolyTime.const []
  have hcond_b : ComputableInPolyTime (fun c => decide ((gc c).1 = false)) enc encBool := by
    fun_prop
  have hcond_0 : ComputableInPolyTime (fun c => decide ((gc c).2.2.length = 0)) enc encBool := by
    fun_prop
  have hcond_1 : ComputableInPolyTime (fun c => decide ((gc c).2.2.length = 1)) enc encBool := by
    fun_prop
  have hcond_2 : ComputableInPolyTime (fun c => decide ((gc c).2.2.length = 2)) enc encBool := by
    fun_prop
  have hfull := ComputableInPolyTime.ite hcond_b
    (ComputableInPolyTime.ite hcond_0 hbr0
      (ComputableInPolyTime.ite hcond_1 hbr1
        (ComputableInPolyTime.ite hcond_2 hbr2 hnil))) hnil
  exact hfull.of_enc_eq fun c => by
    rw [compileGateCode_eq_ite]
    by_cases h1 : (gc c).1 = false <;>
      by_cases h0 : (gc c).2.2.length = 0 <;>
      by_cases h2 : (gc c).2.2.length = 1 <;>
      by_cases h3 : (gc c).2.2.length = 2 <;>
      simp [h1, h0, h2, h3]

/-- `compileGateCodes` is computable in polynomial time. -/
theorem computableInPolyTime_compileGateCodes {γ : Type} {enc : γ ↪ List Bool}
    {W : γ → ℕ} {gs : γ → List GateCode}
    (hW : ComputableInPolyTime W enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun c => compileGateCodes (W c) (gs c)) enc (encList encLayerDesc) := by
  have hstep : ComputableInPolyTime (fun p : ℕ × GateCode => compileGateCode p.1 p.2)
      (encPair encUnary encGateCode) (encList encLayerDesc) :=
    computableInPolyTime_compileGateCode (by fun_prop) (by fun_prop)
  have hmap : ComputableInPolyTime (fun c => (gs c).map (compileGateCode (W c)))
      enc (encList (encList encLayerDesc)) :=
    ComputableInPolyTime.mapWith hstep hW hgs
  unfold compileGateCodes
  exact (ComputableInPolyTime.flatten encLayerDesc).comp hmap

end Papers.arxiv_2108_11454
