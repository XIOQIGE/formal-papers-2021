module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.BilliardBallStadium
public import Papers.arxiv_2112_11607.ReversibleCircuits

/-!
# Section 5.1 (Circuit Compilation): Compiling Universal Reversible Circuits to BBM Layers

This module compiles any well-formed universal reversible logic circuit (`List UnivRevGate` on `w`
wires) into a sequence of synchronized BBM layers (`List BBMLayer` on `M = 2 * w + 3` lanes) using
dual-rail wire encoding with three zero ancillas at lanes `0, 1, 2` and a verified 13-layer Fredkin
gate built from `swapAt`, `switchAt`, and `invSwitchAt`.
-/

public section

namespace Papers.arxiv_2112_11607

/-! ### Dual-Rail Encoding (`M = 2 * w + 3` Lanes) -/

/-- Dual-rail lane encoding of a wire assignment `x` of length `w`: lanes `0, 1, 2` hold zero
ancillas (`false`), and wire `i` occupies lanes `3 + 2 * i` (`!x[i]`) and `3 + 2 * i + 1` (`x[i]`).
-/
@[expose] def dualRailEncode (x : List Bool) : List Bool :=
  [false, false, false] ++ x.flatMap (fun b => [!b, b])

/-- Decode a `w`-wire bit list from a dual-rail lane state by reading the positive rails
`3 + 2 * i + 1`. -/
@[expose] def dualRailDecode (w : ℕ) (st : List Bool) : List Bool :=
  (List.range w).map (fun i => st.getD (3 + 2 * i + 1) false)

private theorem length_flatMap_pair (x : List Bool) :
    (x.flatMap (fun b => [!b, b])).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b rest ih => simp [List.flatMap_cons, ih]; omega

@[simp] theorem length_dualRailEncode (x : List Bool) :
    (dualRailEncode x).length = 2 * x.length + 3 := by
  simp [dualRailEncode]; omega

private theorem getD_flatMap_pair_even (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (x.flatMap (fun b => [!b, b])).getD (2 * i) false = !(x.getD i false) := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [List.flatMap_cons]
    | succ i =>
      have hi' : i < rest.length := by simp at hi; omega
      have hidx : 2 * (i + 1) = (2 * i) + 2 := by omega
      rw [hidx]
      simpa [List.flatMap_cons] using ih i hi'

private theorem getD_flatMap_pair_odd (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (x.flatMap (fun b => [!b, b])).getD (2 * i + 1) false = x.getD i false := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [List.flatMap_cons]
    | succ i =>
      have hi' : i < rest.length := by simp at hi; omega
      have hidx : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
      rw [hidx]
      simpa [List.flatMap_cons] using ih i hi'

theorem dualRailEncode_anc0 (x : List Bool) : (dualRailEncode x).getD 0 false = false := rfl
theorem dualRailEncode_anc1 (x : List Bool) : (dualRailEncode x).getD 1 false = false := rfl
theorem dualRailEncode_anc2 (x : List Bool) : (dualRailEncode x).getD 2 false = false := rfl

theorem dualRailEncode_rail0 (x : List Bool) {i : ℕ} (hi : i < x.length) :
    (dualRailEncode x).getD (3 + 2 * i) false = !(x.getD i false) := by
  have h : 3 + 2 * i = (2 * i) + 3 := by omega
  rw [h]
  simpa [dualRailEncode] using getD_flatMap_pair_even x i hi

theorem dualRailEncode_rail1 (x : List Bool) {i : ℕ} (hi : i < x.length) :
    (dualRailEncode x).getD (3 + 2 * i + 1) false = x.getD i false := by
  have h : 3 + 2 * i + 1 = (2 * i + 1) + 3 := by omega
  rw [h]
  simpa [dualRailEncode] using getD_flatMap_pair_odd x i hi

theorem dualRailDecode_encode (x : List Bool) :
    dualRailDecode x.length (dualRailEncode x) = x := by
  apply List.ext_getElem
  · simp [dualRailDecode]
  · intro i hi _
    simp only [dualRailDecode, List.getElem_map, List.getElem_range]
    have hi' : i < x.length := by simpa [dualRailDecode] using hi
    rw [dualRailEncode_rail1 x hi']
    simp [List.getD_eq_getElem?_getD, hi']

/-! ### Layer Composition & Swap Algebra Helpers -/

theorem evalLayers_append (M : ℕ) (ls₁ ls₂ : List BBMLayer) (st : List Bool) :
    evalLayers M (ls₁ ++ ls₂) st = evalLayers M ls₂ (evalLayers M ls₁ st) := by
  induction ls₁ generalizing st with
  | nil => rfl
  | cons l rest ih => simp [evalLayers_cons, ih]

theorem layersValid_append (M : ℕ) (ls₁ ls₂ : List BBMLayer) (st : List Bool) :
    layersValid M (ls₁ ++ ls₂) st ↔
      layersValid M ls₁ st ∧ layersValid M ls₂ (evalLayers M ls₁ st) := by
  induction ls₁ generalizing st with
  | nil =>
    simp only [List.nil_append, layersValid_nil, evalLayers_nil]
    constructor
    · intro h; exact ⟨by cases ls₂ <;> simp_all [layersValid_nil, layersValid_cons, layerValid_def],
      h⟩
    · exact fun h => h.2
  | cons l rest ih =>
    simp only [List.cons_append, layersValid_cons, evalLayers_cons,
      ih]
    tauto

/-- Permutation action of swapping indices `u` and `v`. -/
@[expose] def applySwap (u v k : ℕ) : ℕ :=
  if k = u then v else if k = v then u else k

theorem applySwap_involutive (u v k : ℕ) : applySwap u v (applySwap u v k) = k := by
  unfold applySwap; split_ifs <;> omega

theorem applySwap_ne {u v k : ℕ} (hu : k ≠ u) (hv : k ≠ v) : applySwap u v k = k := by
  unfold applySwap; simp [hu, hv]

private theorem getD_bbmSwapList (st : List Bool) {i j k : ℕ}
    (hi : i < st.length) (hj : j < st.length) :
    (bbmSwapList st i j).getD k false = st.getD (applySwap i j k) false := by
  unfold applySwap; simp only [bbmSwapList_def]
  by_cases hkj : k = j
  · subst hkj
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_self (by simp; omega)]
    by_cases hki : k = i
    · subst hki; simp [hi]
    · simp [hki, hi]
  · by_cases hki : k = i
    · subst hki
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_set_ne (Ne.symm hkj), List.getElem?_set_self hi]
      simp [hj]
    · simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_set_ne (Ne.symm hkj), List.getElem?_set_ne (Ne.symm hki)]
      simp [hki, hkj]

private theorem list_eq_of_getD {a b : List Bool} (hlen : a.length = b.length)
    (hget : ∀ k < a.length, a.getD k false = b.getD k false) : a = b := by
  apply List.ext_getElem hlen
  intro k hk₁ hk₂
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₁,
    List.getElem?_eq_getElem hk₂, Option.getD_some] using hget k hk₁

theorem bbmSwapList_self (st : List Bool) {i : ℕ} (hi : i < st.length) :
    bbmSwapList st i i = st := by
  apply list_eq_of_getD (by simp [bbmSwapList_def])
  intro k _
  rw [getD_bbmSwapList st hi hi]
  congr 1; unfold applySwap; split_ifs <;> omega

theorem bbmSwapList_comm (st : List Bool) {i j : ℕ} (hi : i < st.length) (hj : j < st.length) :
    bbmSwapList st i j = bbmSwapList st j i := by
  apply list_eq_of_getD (by simp [bbmSwapList_def])
  intro k _
  rw [getD_bbmSwapList st hi hj, getD_bbmSwapList st hj hi]
  congr 1; unfold applySwap; split_ifs <;> omega

theorem bbmSwapList_involutive (st : List Bool) {i j : ℕ}
    (hi : i < st.length) (hj : j < st.length) :
    bbmSwapList (bbmSwapList st i j) i j = st := by
  apply list_eq_of_getD (by simp [bbmSwapList_def])
  intro k _
  have hlen : (bbmSwapList st i j).length = st.length := by simp [bbmSwapList_def]
  rw [getD_bbmSwapList _ (hlen ▸ hi) (hlen ▸ hj), getD_bbmSwapList st hi hj, applySwap_involutive]

theorem bbmSwapList_conj (st : List Bool) {u v p q : ℕ}
    (hu : u < st.length) (hv : v < st.length) (hp : p < st.length) (hq : q < st.length) :
    bbmSwapList (bbmSwapList (bbmSwapList st u v) p q) u v =
      bbmSwapList st (applySwap u v p) (applySwap u v q) := by
  have hlen1 : (bbmSwapList st u v).length = st.length := by simp [bbmSwapList_def]
  have hlen2 : (bbmSwapList (bbmSwapList st u v) p q).length = st.length := by
    simp [bbmSwapList_def]
  have hp' : applySwap u v p < st.length := by unfold applySwap; split_ifs <;> omega
  have hq' : applySwap u v q < st.length := by unfold applySwap; split_ifs <;> omega
  apply list_eq_of_getD (by simp [bbmSwapList_def])
  intro k _
  rw [getD_bbmSwapList _ (hlen2 ▸ hu) (hlen2 ▸ hv),
    getD_bbmSwapList _ (hlen1 ▸ hp) (hlen1 ▸ hq),
    getD_bbmSwapList st hu hv, getD_bbmSwapList st hp' hq']
  congr 1; unfold applySwap; split_ifs <;> omega

/-! ### Arbitrary Two-Lane Swap (`swapTwoLanes`) via Adjacent Swaps -/

/-- Bubble lane `i` rightward by `d` positions using `d` adjacent `swapAt` layers. -/
@[expose] def bubbleRight (i : ℕ) : ℕ → List BBMLayer
  | 0 => []
  | d + 1 => .swapAt i :: bubbleRight (i + 1) d

/-- Swap arbitrary lanes `i` and `j` using at most `2 * |i - j|` adjacent `swapAt` layers. -/
@[expose] def swapTwoLanes (i j : ℕ) : List BBMLayer :=
  if i < j then
    bubbleRight i (j - i) ++ (bubbleRight i (j - i - 1)).reverse
  else if j < i then
    bubbleRight j (i - j) ++ (bubbleRight j (i - j - 1)).reverse
  else []

private theorem bubbleRight_spec (M : ℕ) (i d : ℕ) (h : i + d < M) (st : List Bool)
    (hlen : st.length = M) :
    layersValid M (bubbleRight i d) st ∧
    ∀ k < M, (evalLayers M (bubbleRight i d) st).getD k false =
      if k < i ∨ i + d < k then st.getD k false
      else if k = i + d then st.getD i false
      else st.getD (k + 1) false := by
  induction d generalizing i st with
  | zero =>
    refine ⟨hlen, fun k _ => ?_⟩
    simp only [bubbleRight, evalLayers_nil]
    split_ifs with h1 h2
    · rfl
    · subst h2; rfl
    · omega
  | succ d ih =>
    have hi1 : i + 1 < M := by omega
    have hstep : layerValid M (.swapAt i) st := ⟨hlen, hi1⟩
    have hst1_len : (layerEval M (.swapAt i) st).length = M := by simp [hlen]
    have hih := ih (i + 1) (by omega) (layerEval M (.swapAt i) st) hst1_len
    refine ⟨⟨hstep, hih.1⟩, fun k hk => ?_⟩
    simp only [bubbleRight, evalLayers_cons]
    rw [hih.2 k hk]
    simp only [layerEval_def, hi1, ↓reduceIte]
    have hiM : i < st.length := by omega
    have hi1M : i + 1 < st.length := by omega
    split_ifs <;> rw [getD_bbmSwapList st hiM hi1M] <;>
      (unfold applySwap; split_ifs <;> (try rfl) <;> (try omega))
    congr 1; omega

private theorem bubbleRight_reverse_spec (M : ℕ) (i d : ℕ) (h : i + d < M) (st : List Bool)
    (hlen : st.length = M) :
    layersValid M (bubbleRight i d).reverse st ∧
    ∀ k < M, (evalLayers M (bubbleRight i d).reverse st).getD k false =
      if k < i ∨ i + d < k then st.getD k false
      else if k = i then st.getD (i + d) false
      else st.getD (k - 1) false := by
  induction d generalizing i st with
  | zero =>
    refine ⟨hlen, fun k _ => ?_⟩
    simp only [bubbleRight, List.reverse_nil, evalLayers_nil]
    split_ifs with h1 h2
    · rfl
    · subst h2; rfl
    · omega
  | succ d ih =>
    simp only [bubbleRight, List.reverse_cons]
    have hih := ih (i + 1) (by omega) st hlen
    set st1 := evalLayers M (bubbleRight (i + 1) d).reverse st
    have hst1_len : st1.length = M := by simp [st1, hlen]
    have hi1 : i + 1 < M := by omega
    rw [layersValid_append, evalLayers_append]
    refine ⟨⟨hih.1, ⟨⟨hst1_len, hi1⟩, by simp [layersValid_nil, layerEval_def,
      hi1, bbmSwapList_def, hlen]⟩⟩,
      fun k hk => ?_⟩
    simp only [evalLayers_nil, evalLayers_cons, layerEval_def, hi1, ↓reduceIte]
    rw [getD_bbmSwapList st1 (by omega) (by omega)]
    have h_app_lt : applySwap i (i + 1) k < M := by unfold applySwap; split_ifs <;> omega
    rw [hih.2 (applySwap i (i + 1) k) h_app_lt]
    unfold applySwap
    split_ifs <;> (try rfl) <;> (try omega)
    all_goals congr 1; omega

private theorem swapTwoLanes_lt_spec (M i j : ℕ) (hij : i < j) (hj : j < M) (st : List Bool)
    (hlen : st.length = M) :
    layersValid M (bubbleRight i (j - i) ++ (bubbleRight i (j - i - 1)).reverse) st ∧
    evalLayers M (bubbleRight i (j - i) ++ (bubbleRight i (j - i - 1)).reverse) st =
      bbmSwapList st i j := by
  have h1 := bubbleRight_spec M i (j - i) (by omega) st hlen
  set st1 := evalLayers M (bubbleRight i (j - i)) st
  have hst1_len : st1.length = M := by simp [st1, hlen]
  have h2 := bubbleRight_reverse_spec M i (j - i - 1) (by omega) st1 hst1_len
  rw [layersValid_append, evalLayers_append]
  refine ⟨⟨h1.1, h2.1⟩, ?_⟩
  apply list_eq_of_getD (by simp [bbmSwapList_def, hlen])
  intro k hk
  have hkM : k < M := by simpa [hlen] using hk
  rw [h2.2 k hkM, getD_bbmSwapList st (by omega) (by omega)]
  split_ifs with h_out h_eq
  · rw [h1.2 k hkM]
    unfold applySwap
    split_ifs <;> (try rfl) <;> omega
  · subst h_eq
    rw [h1.2 (k + (j - k - 1)) (by omega)]
    unfold applySwap
    split_ifs <;> (try rfl) <;> (try omega)
    congr 1; omega
  · rw [h1.2 (k - 1) (by omega)]
    unfold applySwap
    split_ifs <;> (try rfl) <;> (try omega)
    congr 1; omega

theorem swapTwoLanes_spec (M i j : ℕ) (hi : i < M) (hj : j < M) (st : List Bool)
    (hlen : st.length = M) :
    layersValid M (swapTwoLanes i j) st ∧
    evalLayers M (swapTwoLanes i j) st = bbmSwapList st i j := by
  unfold swapTwoLanes
  split_ifs with h1 h2
  · exact swapTwoLanes_lt_spec M i j h1 hj st hlen
  · have h := swapTwoLanes_lt_spec M j i h2 hi st hlen
    exact ⟨h.1, h.2.trans (bbmSwapList_comm st (by omega) (by omega))⟩
  · have heq : i = j := by omega
    subst heq
    exact ⟨hlen, (bbmSwapList_self st (by omega)).symm⟩

/-! ### 5-Lane Ancilla-Preserving Fredkin Gate (`fredkin5Layers`) & Routed CSWAP (`cswapAt`) -/

/-- 13-layer BBM Fredkin gate on lanes `0..4`: maps `(0, x, c, y, 0)` to
`(0, if c then y else x, c, if c then x else y, 0)`, preserving all lanes `≥ 5`. -/
@[expose] def fredkin5Layers : List BBMLayer :=
  [ .switchAt 0,
    .swapAt 3, .swapAt 2, .swapAt 3,
    .switchAt 2,
    .swapAt 1, .swapAt 2, .swapAt 1,
    .invSwitchAt 2,
    .swapAt 3, .swapAt 2, .swapAt 3,
    .invSwitchAt 0 ]

theorem fredkin5Layers_spec (M : ℕ) (hM : 5 ≤ M) (st : List Bool)
    (hlen : st.length = M) (h0 : st.getD 0 false = false) (h4 : st.getD 4 false = false) :
    layersValid M fredkin5Layers st ∧
    evalLayers M fredkin5Layers st =
      if st.getD 2 false then bbmSwapList st 1 3 else st := by
  rcases st with _ | ⟨a0, _ | ⟨x, _ | ⟨c, _ | ⟨y, _ | ⟨a4, rest⟩⟩⟩⟩⟩
  · simp at hlen; omega
  · simp at hlen; omega
  · simp at hlen; omega
  · simp at hlen; omega
  · simp at hlen; omega
  · simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h4
    subst h0; subst h4
    have hM1 : 1 < M := by omega
    have hM2 : 2 < M := by omega
    have hM3 : 3 < M := by omega
    have hM4 : 4 < M := by omega
    have hlen' : rest.length + 1 + 1 + 1 + 1 + 1 = M := by
      simpa [List.length_cons] using hlen
    cases x <;> cases c <;> cases y <;>
      simp [fredkin5Layers, layersValid_nil, layersValid_cons, layerValid_def, evalLayers_nil,
        evalLayers_cons, layerEval_def, bbmSwapList_def,
        hlen, hlen', hM1, hM2, hM3, hM4, List.getElem?_cons_zero, Option.getD_some]

/-- Controlled swap on arbitrary 5 distinct lanes `(a₀, x, c, y, a₁)` with `st[a₀]=st[a₁]=false`:
swaps `x` and `y` iff `st[c] = true`, leaving all other lanes (including both ancillas) fixed. -/
@[expose] def cswapAt (a₀ x c y a₁ : ℕ) : List BBMLayer :=
  let p1 := applySwap 0 a₀ x
  let p2 := applySwap 1 p1 (applySwap 0 a₀ c)
  let p3 := applySwap 2 p2 (applySwap 1 p1 (applySwap 0 a₀ y))
  let p4 := applySwap 3 p3 (applySwap 2 p2 (applySwap 1 p1 (applySwap 0 a₀ a₁)))
  swapTwoLanes 0 a₀ ++ swapTwoLanes 1 p1 ++ swapTwoLanes 2 p2 ++
  swapTwoLanes 3 p3 ++ swapTwoLanes 4 p4 ++
  fredkin5Layers ++
  swapTwoLanes 4 p4 ++ swapTwoLanes 3 p3 ++ swapTwoLanes 2 p2 ++
  swapTwoLanes 1 p1 ++ swapTwoLanes 0 a₀

private theorem cswapAt_algebra {M a₀ x c y p1 y1 p2 y2 p3 p4 : ℕ}
    (st : List Bool) (hlen : st.length = M) (hM5 : 5 ≤ M)
    (ha₀ : a₀ < M) (hp1_lt : p1 < M)
    (hy1_lt : y1 < M) (hp2_lt : p2 < M) (hp2_ge : 2 ≤ p2)
    (hy2_lt : y2 < M) (hp3_lt : p3 < M) (hp3_ge : 3 ≤ p3)
    (hp4_lt : p4 < M) (hp4_ge : 4 ≤ p4)
    (hp1_def : p1 = applySwap 0 a₀ x) (hy1_def : y1 = applySwap 0 a₀ y)
    (hy2_def : y2 = applySwap 1 p1 y1) (hp3_def : p3 = applySwap 2 p2 y2) :
    let s1 := bbmSwapList st 0 a₀
    let s2 := bbmSwapList s1 1 p1
    let s3 := bbmSwapList s2 2 p2
    let s4 := bbmSwapList s3 3 p3
    let s5 := bbmSwapList s4 4 p4
    let s5' := if st.getD c false then bbmSwapList s5 1 3 else s5
    let s4' := bbmSwapList s5' 4 p4
    let s3' := bbmSwapList s4' 3 p3
    let s2' := bbmSwapList s3' 2 p2
    let s1' := bbmSwapList s2' 1 p1
    bbmSwapList s1' 0 a₀ = if st.getD c false then bbmSwapList st x y else st := by
  intro s1 s2 s3 s4 s5 s5' s4' s3' s2' s1'
  have hl1 : s1.length = M := by simp [s1, bbmSwapList_def, hlen]
  have hl2 : s2.length = M := by simp [s2, bbmSwapList_def, hl1]
  have hl3 : s3.length = M := by simp [s3, bbmSwapList_def, hl2]
  have hl4 : s4.length = M := by simp [s4, bbmSwapList_def, hl3]
  have hs1 : s1 = bbmSwapList st 0 a₀ := rfl
  have hs2 : s2 = bbmSwapList s1 1 p1 := rfl
  have hs3 : s3 = bbmSwapList s2 2 p2 := rfl
  have hs4 : s4 = bbmSwapList s3 3 p3 := rfl
  have hs5 : s5 = bbmSwapList s4 4 p4 := rfl
  have hs5'_def : s5' = if st.getD c false then bbmSwapList s5 1 3 else s5 := rfl
  have hs4' : s4' = bbmSwapList s5' 4 p4 := rfl
  have hs3' : s3' = bbmSwapList s4' 3 p3 := rfl
  have hs2' : s2' = bbmSwapList s3' 2 p2 := rfl
  have hs1' : s1' = bbmSwapList s2' 1 p1 := rfl
  clear_value s1 s2 s3 s4 s5 s5' s4' s3' s2' s1'
  by_cases hc_val : st.getD c false = true
  · simp only [hc_val, ↓reduceIte]
    have hs5'_eq : s5' = bbmSwapList s5 1 3 := by rw [hs5'_def, hc_val]; simp only [↓reduceIte]
    have hs4'_eq : s4' = bbmSwapList s4 1 3 := by
      rw [hs4', hs5'_eq, hs5,
        bbmSwapList_conj s4 (by rw [hl4]; omega) (by rw [hl4]; omega)
          (by rw [hl4]; omega) (by rw [hl4]; omega),
        applySwap_ne (by omega) (by omega), applySwap_ne (by omega) (by omega)]
    have hs3'_eq : s3' = bbmSwapList s3 1 p3 := by
      rw [hs3', hs4'_eq, hs4,
        bbmSwapList_conj s3 (by rw [hl3]; omega) (by rw [hl3]; omega)
          (by rw [hl3]; omega) (by rw [hl3]; omega),
        applySwap_ne (by omega) (by omega),
        show applySwap 3 p3 3 = p3 by simp [applySwap]]
    have hs2'_eq : s2' = bbmSwapList s2 1 y2 := by
      rw [hs2', hs3'_eq, hs3,
        bbmSwapList_conj s2 (by rw [hl2]; omega) (by rw [hl2]; omega)
          (by rw [hl2]; omega) (by rw [hl2]; omega),
        applySwap_ne (by omega) (by omega), hp3_def, applySwap_involutive 2 p2 y2]
    have hs1'_eq : s1' = bbmSwapList s1 p1 y1 := by
      rw [hs1', hs2'_eq, hs2,
        bbmSwapList_conj s1 (by rw [hl1]; omega) (by rw [hl1]; omega)
          (by rw [hl1]; omega) (by rw [hl1]; omega),
        show applySwap 1 p1 1 = p1 by simp [applySwap], hy2_def, applySwap_involutive 1 p1 y1]
    rw [hs1'_eq, hs1,
      bbmSwapList_conj st (by rw [hlen]; omega) (by rw [hlen]; omega)
        (by rw [hlen]; omega) (by rw [hlen]; omega),
      hp1_def, hy1_def, applySwap_involutive 0 a₀ x, applySwap_involutive 0 a₀ y]
  · simp only [hc_val, Bool.false_eq_true, ↓reduceIte]
    have hs5'_eq : s5' = s5 := by rw [hs5'_def]; simp only [hc_val, Bool.false_eq_true, ↓reduceIte]
    have hs4'_eq : s4' = s4 := by
      rw [hs4', hs5'_eq, hs5]
      exact bbmSwapList_involutive s4 (by rw [hl4]; omega) (by rw [hl4]; omega)
    have hs3'_eq : s3' = s3 := by
      rw [hs3', hs4'_eq, hs4]
      exact bbmSwapList_involutive s3 (by rw [hl3]; omega) (by rw [hl3]; omega)
    have hs2'_eq : s2' = s2 := by
      rw [hs2', hs3'_eq, hs3]
      exact bbmSwapList_involutive s2 (by rw [hl2]; omega) (by rw [hl2]; omega)
    have hs1'_eq : s1' = s1 := by
      rw [hs1', hs2'_eq, hs2]
      exact bbmSwapList_involutive s1 (by rw [hl1]; omega) (by rw [hl1]; omega)
    rw [hs1'_eq, hs1]
    exact bbmSwapList_involutive st (by rw [hlen]; omega) (by rw [hlen]; omega)

theorem cswapAt_spec (M a₀ x c y a₁ : ℕ)
    (ha₀ : a₀ < M) (hx : x < M) (hc : c < M) (hy : y < M) (ha₁ : a₁ < M)
    (h0x : a₀ ≠ x) (h0c : a₀ ≠ c) (h0y : a₀ ≠ y) (h01 : a₀ ≠ a₁)
    (hxc : x ≠ c) (hxy : x ≠ y) (hx1 : x ≠ a₁)
    (hcy : c ≠ y) (hc1 : c ≠ a₁) (hy1 : y ≠ a₁)
    (st : List Bool) (hlen : st.length = M)
    (hz0 : st.getD a₀ false = false) (hz1 : st.getD a₁ false = false) :
    layersValid M (cswapAt a₀ x c y a₁) st ∧
    evalLayers M (cswapAt a₀ x c y a₁) st =
      if st.getD c false then bbmSwapList st x y else st := by
  have hM5 : 5 ≤ M := by omega
  set p1 := applySwap 0 a₀ x
  set c1 := applySwap 0 a₀ c
  set y1 := applySwap 0 a₀ y
  set a1_1 := applySwap 0 a₀ a₁
  set p2 := applySwap 1 p1 c1
  set y2 := applySwap 1 p1 y1
  set a1_2 := applySwap 1 p1 a1_1
  set p3 := applySwap 2 p2 y2
  set a1_3 := applySwap 2 p2 a1_2
  set p4 := applySwap 3 p3 a1_3
  have hp1_lt : p1 < M := by simp only [p1, applySwap]; split_ifs <;> omega
  have hp1_ge : 1 ≤ p1 := by simp only [p1, applySwap]; split_ifs <;> omega
  have hc1_lt : c1 < M := by simp only [c1, applySwap]; split_ifs <;> omega
  have hc1_ge : 1 ≤ c1 := by simp only [c1, applySwap]; split_ifs <;> omega
  have hy1_lt : y1 < M := by simp only [y1, applySwap]; split_ifs <;> omega
  have hy1_ge : 1 ≤ y1 := by simp only [y1, applySwap]; split_ifs <;> omega
  have ha11_lt : a1_1 < M := by simp only [a1_1, applySwap]; split_ifs <;> omega
  have ha11_ge : 1 ≤ a1_1 := by simp only [a1_1, applySwap]; split_ifs <;> omega
  have h_p1_c1 : p1 ≠ c1 := by simp only [p1, c1, applySwap]; split_ifs <;> omega
  have h_p1_y1 : p1 ≠ y1 := by simp only [p1, y1, applySwap]; split_ifs <;> omega
  have h_p1_a11 : p1 ≠ a1_1 := by simp only [p1, a1_1, applySwap]; split_ifs <;> omega
  have h_c1_y1 : c1 ≠ y1 := by simp only [c1, y1, applySwap]; split_ifs <;> omega
  have h_c1_a11 : c1 ≠ a1_1 := by simp only [c1, a1_1, applySwap]; split_ifs <;> omega
  have h_y1_a11 : y1 ≠ a1_1 := by simp only [y1, a1_1, applySwap]; split_ifs <;> omega
  have hp2_lt : p2 < M := by simp only [p2, applySwap]; split_ifs <;> omega
  have hp2_ge : 2 ≤ p2 := by simp only [p2, applySwap]; split_ifs <;> omega
  have hy2_lt : y2 < M := by simp only [y2, applySwap]; split_ifs <;> omega
  have hy2_ge : 2 ≤ y2 := by simp only [y2, applySwap]; split_ifs <;> omega
  have ha12_lt : a1_2 < M := by simp only [a1_2, applySwap]; split_ifs <;> omega
  have ha12_ge : 2 ≤ a1_2 := by simp only [a1_2, applySwap]; split_ifs <;> omega
  have h_p2_y2 : p2 ≠ y2 := by simp only [p2, y2, applySwap]; split_ifs <;> omega
  have h_p2_a12 : p2 ≠ a1_2 := by simp only [p2, a1_2, applySwap]; split_ifs <;> omega
  have h_y2_a12 : y2 ≠ a1_2 := by simp only [y2, a1_2, applySwap]; split_ifs <;> omega
  have hp3_lt : p3 < M := by simp only [p3, applySwap]; split_ifs <;> omega
  have hp3_ge : 3 ≤ p3 := by simp only [p3, applySwap]; split_ifs <;> omega
  have ha13_lt : a1_3 < M := by simp only [a1_3, applySwap]; split_ifs <;> omega
  have ha13_ge : 3 ≤ a1_3 := by simp only [a1_3, applySwap]; split_ifs <;> omega
  have h_p3_a13 : p3 ≠ a1_3 := by simp only [p3, a1_3, applySwap]; split_ifs <;> omega
  have hp4_lt : p4 < M := by simp only [p4, applySwap]; split_ifs <;> omega
  have hp4_ge : 4 ≤ p4 := by simp only [p4, applySwap]; split_ifs <;> omega
  -- Forward routing states
  set s1 := bbmSwapList st 0 a₀
  set s2 := bbmSwapList s1 1 p1
  set s3 := bbmSwapList s2 2 p2
  set s4 := bbmSwapList s3 3 p3
  set s5 := bbmSwapList s4 4 p4
  have hl1 : s1.length = M := by simp [s1, bbmSwapList_def, hlen]
  have hl2 : s2.length = M := by simp [s2, bbmSwapList_def, hl1]
  have hl3 : s3.length = M := by simp [s3, bbmSwapList_def, hl2]
  have hl4 : s4.length = M := by simp [s4, bbmSwapList_def, hl3]
  have hl5 : s5.length = M := by simp [s5, bbmSwapList_def, hl4]
  have hs5_0 : s5.getD 0 false = false := by
    rw [getD_bbmSwapList s4 (by omega) (by omega), applySwap_ne (by omega) (by omega),
      getD_bbmSwapList s3 (by omega) (by omega), applySwap_ne (by omega) (by omega),
      getD_bbmSwapList s2 (by omega) (by omega), applySwap_ne (by omega) (by omega),
      getD_bbmSwapList s1 (by omega) (by omega), applySwap_ne (by omega) (by omega),
      getD_bbmSwapList st (by omega) (by omega)]
    simpa [applySwap] using hz0
  have hs5_2 : s5.getD 2 false = st.getD c false := by
    rw [getD_bbmSwapList s4 (by omega) (by omega), applySwap_ne (by omega) (by omega),
      getD_bbmSwapList s3 (by omega) (by omega), applySwap_ne (by omega) (by omega),
      getD_bbmSwapList s2 (by omega) (by omega)]
    have h2 : applySwap 2 p2 2 = p2 := by simp [applySwap]
    rw [h2, getD_bbmSwapList s1 (by omega) (by omega)]
    have h2' : applySwap 1 p1 p2 = c1 := applySwap_involutive 1 p1 c1
    rw [h2', getD_bbmSwapList st (by omega) (by omega), applySwap_involutive 0 a₀ c]
  have hs5_4 : s5.getD 4 false = false := by
    rw [getD_bbmSwapList s4 (by omega) (by omega)]
    have h4 : applySwap 4 p4 4 = p4 := by simp [applySwap]
    rw [h4, getD_bbmSwapList s3 (by omega) (by omega), applySwap_involutive 3 p3 a1_3,
      getD_bbmSwapList s2 (by omega) (by omega), applySwap_involutive 2 p2 a1_2,
      getD_bbmSwapList s1 (by omega) (by omega), applySwap_involutive 1 p1 a1_1,
      getD_bbmSwapList st (by omega) (by omega), applySwap_involutive 0 a₀ a₁]
    exact hz1
  -- Evaluate forward swaps, Fredkin, and reverse swaps
  have hcomp : ∀ {l₁ l₂ : List BBMLayer} {a b c : List Bool},
      (layersValid M l₁ a ∧ evalLayers M l₁ a = b) →
      (layersValid M l₂ b ∧ evalLayers M l₂ b = c) →
      layersValid M (l₁ ++ l₂) a ∧ evalLayers M (l₁ ++ l₂) a = c := by
    intro l₁ l₂ a b c h₁ h₂
    rw [layersValid_append, evalLayers_append, h₁.2]
    exact ⟨⟨h₁.1, h₂.1⟩, h₂.2⟩
  have hf0 : layersValid M (swapTwoLanes 0 a₀) st ∧ evalLayers M (swapTwoLanes 0 a₀) st = s1 :=
    swapTwoLanes_spec M 0 a₀ (by omega) ha₀ st hlen
  have hf1 : layersValid M (swapTwoLanes 1 p1) s1 ∧ evalLayers M (swapTwoLanes 1 p1) s1 = s2 :=
    swapTwoLanes_spec M 1 p1 (by omega) hp1_lt s1 hl1
  have hf2 : layersValid M (swapTwoLanes 2 p2) s2 ∧ evalLayers M (swapTwoLanes 2 p2) s2 = s3 :=
    swapTwoLanes_spec M 2 p2 (by omega) hp2_lt s2 hl2
  have hf3 : layersValid M (swapTwoLanes 3 p3) s3 ∧ evalLayers M (swapTwoLanes 3 p3) s3 = s4 :=
    swapTwoLanes_spec M 3 p3 (by omega) hp3_lt s3 hl3
  have hf4 : layersValid M (swapTwoLanes 4 p4) s4 ∧ evalLayers M (swapTwoLanes 4 p4) s4 = s5 :=
    swapTwoLanes_spec M 4 p4 (by omega) hp4_lt s4 hl4
  have hfred := fredkin5Layers_spec M hM5 s5 hl5 hs5_0 hs5_4
  set s5' := if st.getD c false then bbmSwapList s5 1 3 else s5
  have hfred' : layersValid M fredkin5Layers s5 ∧ evalLayers M fredkin5Layers s5 = s5' :=
    ⟨hfred.1, by rw [hfred.2, hs5_2]⟩
  have hl5' : s5'.length = M := by unfold s5'; split_ifs <;> simp [bbmSwapList_def, hl5]
  set s4' := bbmSwapList s5' 4 p4
  have hb4 : layersValid M (swapTwoLanes 4 p4) s5' ∧ evalLayers M (swapTwoLanes 4 p4) s5' = s4' :=
    swapTwoLanes_spec M 4 p4 (by omega) hp4_lt s5' hl5'
  have hl4' : s4'.length = M := by simp [s4', bbmSwapList_def, hl5']
  set s3' := bbmSwapList s4' 3 p3
  have hb3 : layersValid M (swapTwoLanes 3 p3) s4' ∧ evalLayers M (swapTwoLanes 3 p3) s4' = s3' :=
    swapTwoLanes_spec M 3 p3 (by omega) hp3_lt s4' hl4'
  have hl3' : s3'.length = M := by simp [s3', bbmSwapList_def, hl4']
  set s2' := bbmSwapList s3' 2 p2
  have hb2 : layersValid M (swapTwoLanes 2 p2) s3' ∧ evalLayers M (swapTwoLanes 2 p2) s3' = s2' :=
    swapTwoLanes_spec M 2 p2 (by omega) hp2_lt s3' hl3'
  have hl2' : s2'.length = M := by simp [s2', bbmSwapList_def, hl3']
  set s1' := bbmSwapList s2' 1 p1
  have hb1 : layersValid M (swapTwoLanes 1 p1) s2' ∧ evalLayers M (swapTwoLanes 1 p1) s2' = s1' :=
    swapTwoLanes_spec M 1 p1 (by omega) hp1_lt s2' hl2'
  have hl1' : s1'.length = M := by simp [s1', bbmSwapList_def, hl2']
  have hb0 := swapTwoLanes_spec M 0 a₀ (by omega) ha₀ s1' hl1'
  have hall := hcomp (hcomp (hcomp (hcomp (hcomp (hcomp (hcomp (hcomp (hcomp (hcomp
    hf0 hf1) hf2) hf3) hf4) hfred') hb4) hb3) hb2) hb1) hb0
  exact ⟨hall.1, hall.2.trans (cswapAt_algebra st hlen hM5 ha₀ hp1_lt hy1_lt hp2_lt hp2_ge
    hy2_lt hp3_lt hp3_ge hp4_lt hp4_ge rfl rfl rfl rfl)⟩

/-! ### Compiling Universal Reversible Logic Gates & Circuits -/

/-- Compile a single `UnivRevGate` to a sequence of BBM layers on dual-rail lanes `0..2*w+2`. -/
@[expose] def compileGate : UnivRevGate → List BBMLayer
  | .not t => [.swapAt (3 + 2 * t)]
  | .cnot c t => cswapAt 0 (3 + 2 * t) (3 + 2 * c + 1) (3 + 2 * t + 1) 1
  | .fredkin c a b =>
    cswapAt 0 (3 + 2 * a) (3 + 2 * c + 1) (3 + 2 * b) 1 ++
    cswapAt 0 (3 + 2 * a + 1) (3 + 2 * c + 1) (3 + 2 * b + 1) 1
  | .toffoli c₁ c₂ t =>
    swapTwoLanes 1 (3 + 2 * c₂ + 1) ++
    swapTwoLanes 2 (3 + 2 * c₁ + 1) ++
    [.switchAt 0] ++
    cswapAt (3 + 2 * c₂ + 1) (3 + 2 * t) 1 (3 + 2 * t + 1) (3 + 2 * c₁ + 1) ++
    [.invSwitchAt 0] ++
    swapTwoLanes 2 (3 + 2 * c₁ + 1) ++
    swapTwoLanes 1 (3 + 2 * c₂ + 1)

/-- Compile a universal reversible circuit to a non-empty list of BBM layers. -/
@[expose] def compileCircuit (gs : List UnivRevGate) : List BBMLayer :=
  if gs.isEmpty then [.delayAll] else gs.flatMap compileGate

private theorem dualRailEncode_toggleBit (x : List Bool) {t : ℕ} (ht : t < x.length) :
    bbmSwapList (dualRailEncode x) (3 + 2 * t) (3 + 2 * t + 1) =
      dualRailEncode (toggleBit x t) := by
  have hlen : (dualRailEncode x).length = 2 * x.length + 3 := length_dualRailEncode x
  apply list_eq_of_getD (by simp [bbmSwapList_def, toggleBit_def])
  intro k hk
  rw [getD_bbmSwapList _ (by omega) (by omega)]
  have hlen_t : (toggleBit x t).length = x.length := length_toggleBit x t
  rcases k with _ | _ | _ | k'
  · rw [applySwap_ne (by omega) (by omega), dualRailEncode_anc0, dualRailEncode_anc0]
  · rw [applySwap_ne (by omega) (by omega), dualRailEncode_anc1, dualRailEncode_anc1]
  · rw [applySwap_ne (by omega) (by omega), dualRailEncode_anc2, dualRailEncode_anc2]
  · have hi : k' / 2 < x.length := by simp [bbmSwapList_def, hlen] at hk; omega
    by_cases hpar : k' % 2 = 0
    · have hk_eq : k' + 3 = 3 + 2 * (k' / 2) := by omega
      rw [hk_eq, dualRailEncode_rail0 (toggleBit x t) (by omega)]
      by_cases hit : k' / 2 = t
      · subst hit
        rw [show applySwap (3 + 2 * (k' / 2)) (3 + 2 * (k' / 2) + 1) (3 + 2 * (k' / 2)) =
            3 + 2 * (k' / 2) + 1 by simp [applySwap]]
        rw [dualRailEncode_rail1 x hi]
        simp [toggleBit_def, List.getD_eq_getElem?_getD, hi]
      · rw [applySwap_ne (by omega) (by omega), dualRailEncode_rail0 x hi]
        simp [toggleBit_def, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hit)]
    · have hk_eq : k' + 3 = 3 + 2 * (k' / 2) + 1 := by omega
      rw [hk_eq, dualRailEncode_rail1 (toggleBit x t) (by omega)]
      by_cases hit : k' / 2 = t
      · subst hit
        rw [show applySwap (3 + 2 * (k' / 2)) (3 + 2 * (k' / 2) + 1) (3 + 2 * (k' / 2) + 1) =
            3 + 2 * (k' / 2) by simp [applySwap]]
        rw [dualRailEncode_rail0 x hi]
        simp [toggleBit_def, List.getD_eq_getElem?_getD, hi]
      · rw [applySwap_ne (by omega) (by omega), dualRailEncode_rail1 x hi]
        simp [toggleBit_def, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hit)]

private theorem dualRailEncode_swapBits (x : List Bool) {a b : ℕ}
    (ha : a < x.length) (hb : b < x.length) (hab : a ≠ b) :
    bbmSwapList (bbmSwapList (dualRailEncode x) (3 + 2 * a) (3 + 2 * b))
        (3 + 2 * a + 1) (3 + 2 * b + 1) =
      dualRailEncode (swapBits x a b) := by
  have hlen : (dualRailEncode x).length = 2 * x.length + 3 := length_dualRailEncode x
  have hlen1 : (bbmSwapList (dualRailEncode x) (3 + 2 * a) (3 + 2 * b)).length =
      2 * x.length + 3 := by simp [bbmSwapList_def, hlen]
  apply list_eq_of_getD (by simp [bbmSwapList_def, swapBits_def])
  intro k hk
  rw [getD_bbmSwapList _ (by omega) (by omega), getD_bbmSwapList _ (by omega) (by omega)]
  have hlen_s : (swapBits x a b).length = x.length := length_swapBits x a b
  rcases k with _ | _ | _ | k'
  · rw [applySwap_ne (u := 3 + 2 * a + 1) (v := 3 + 2 * b + 1) (by omega) (by omega),
      applySwap_ne (u := 3 + 2 * a) (v := 3 + 2 * b) (by omega) (by omega),
      dualRailEncode_anc0, dualRailEncode_anc0]
  · rw [applySwap_ne (u := 3 + 2 * a + 1) (v := 3 + 2 * b + 1) (by omega) (by omega),
      applySwap_ne (u := 3 + 2 * a) (v := 3 + 2 * b) (by omega) (by omega),
      dualRailEncode_anc1, dualRailEncode_anc1]
  · rw [applySwap_ne (u := 3 + 2 * a + 1) (v := 3 + 2 * b + 1) (by omega) (by omega),
      applySwap_ne (u := 3 + 2 * a) (v := 3 + 2 * b) (by omega) (by omega),
      dualRailEncode_anc2, dualRailEncode_anc2]
  · have hi : k' / 2 < x.length := by simp [bbmSwapList_def, hlen] at hk; omega
    by_cases hpar : k' % 2 = 0
    · have hk_eq : k' + 3 = 3 + 2 * (k' / 2) := by omega
      rw [hk_eq, dualRailEncode_rail0 (swapBits x a b) (by omega),
        applySwap_ne (u := 3 + 2 * a + 1) (v := 3 + 2 * b + 1) (by omega) (by omega)]
      by_cases hia : k' / 2 = a
      · subst hia
        rw [show applySwap (3 + 2 * (k' / 2)) (3 + 2 * b) (3 + 2 * (k' / 2)) =
            3 + 2 * b by simp [applySwap], dualRailEncode_rail0 x hb]
        simp [swapBits_def, List.getD_eq_getElem?_getD, List.getElem_set_ne (Ne.symm hab), hi, hb]
      · by_cases hib : k' / 2 = b
        · subst hib
          rw [show applySwap (3 + 2 * a) (3 + 2 * (k' / 2)) (3 + 2 * (k' / 2)) =
              3 + 2 * a by unfold applySwap; split_ifs <;> omega, dualRailEncode_rail0 x ha]
          simp [swapBits_def, List.getD_eq_getElem?_getD, ha, hi]
        · rw [applySwap_ne (u := 3 + 2 * a) (v := 3 + 2 * b) (by omega) (by omega),
            dualRailEncode_rail0 x hi]
          simp [swapBits_def, List.getD_eq_getElem?_getD,
            List.getElem?_set_ne (Ne.symm hib), List.getElem?_set_ne (Ne.symm hia)]
    · have hk_eq : k' + 3 = 3 + 2 * (k' / 2) + 1 := by omega
      rw [hk_eq, dualRailEncode_rail1 (swapBits x a b) (by omega)]
      by_cases hia : k' / 2 = a
      · subst hia
        rw [show applySwap (3 + 2 * (k' / 2) + 1) (3 + 2 * b + 1) (3 + 2 * (k' / 2) + 1) =
            3 + 2 * b + 1 by simp [applySwap],
          applySwap_ne (u := 3 + 2 * (k' / 2)) (v := 3 + 2 * b) (by omega) (by omega),
          dualRailEncode_rail1 x hb]
        simp [swapBits_def, List.getD_eq_getElem?_getD, List.getElem_set_ne (Ne.symm hab), hi, hb]
      · by_cases hib : k' / 2 = b
        · subst hib
          rw [show applySwap (3 + 2 * a + 1) (3 + 2 * (k' / 2) + 1) (3 + 2 * (k' / 2) + 1) =
              3 + 2 * a + 1 by unfold applySwap; split_ifs <;> omega,
            applySwap_ne (u := 3 + 2 * a) (v := 3 + 2 * (k' / 2)) (by omega) (by omega),
            dualRailEncode_rail1 x ha]
          simp [swapBits_def, List.getD_eq_getElem?_getD, ha, hi]
        · rw [applySwap_ne (u := 3 + 2 * a + 1) (v := 3 + 2 * b + 1) (by omega) (by omega),
            applySwap_ne (u := 3 + 2 * a) (v := 3 + 2 * b) (by omega) (by omega),
            dualRailEncode_rail1 x hi]
          simp [swapBits_def, List.getD_eq_getElem?_getD,
            List.getElem?_set_ne (Ne.symm hib), List.getElem?_set_ne (Ne.symm hia)]

/-- Exact soundness of `compileGate` on dual-rail encoded wire states. -/
theorem compileGate_spec (g : UnivRevGate) (x : List Bool) (hwf : g.wf x.length = true) :
    layersValid (2 * x.length + 3) (compileGate g) (dualRailEncode x) ∧
    evalLayers (2 * x.length + 3) (compileGate g) (dualRailEncode x) =
      dualRailEncode (g.eval x) := by
  set M := 2 * x.length + 3
  set st := dualRailEncode x
  have hlen : st.length = M := length_dualRailEncode x
  cases g with
  | not t =>
    simp only [UnivRevGate.wf_def, decide_eq_true_eq] at hwf
    simp only [compileGate, UnivRevGate.eval_def, layersValid_nil, layersValid_cons, layerValid_def,
      evalLayers_nil, evalLayers_cons, layerEval_def]
    have hlt : 3 + 2 * t + 1 < M := by omega
    refine ⟨⟨⟨hlen, hlt⟩, by simp [hlt, bbmSwapList_def, hlen]⟩, ?_⟩
    simp only [hlt, ↓reduceIte]
    exact dualRailEncode_toggleBit x hwf
  | cnot c t =>
    simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨hc, ht⟩, hct⟩
    have hcs := cswapAt_spec M 0 (3 + 2 * t) (3 + 2 * c + 1) (3 + 2 * t + 1) 1
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) st hlen (dualRailEncode_anc0 x) (dualRailEncode_anc1 x)
    refine ⟨hcs.1, ?_⟩
    rw [compileGate, hcs.2, dualRailEncode_rail1 x hc, UnivRevGate.eval_cnot]
    split_ifs
    · exact dualRailEncode_toggleBit x ht
    · rfl
  | fredkin c a b =>
    simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨⟨⟨⟨hc, ha⟩, hb⟩, hca⟩, hcb⟩, hab⟩
    have hcs1 := cswapAt_spec M 0 (3 + 2 * a) (3 + 2 * c + 1) (3 + 2 * b) 1
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) st hlen (dualRailEncode_anc0 x) (dualRailEncode_anc1 x)
    set st1 := if st.getD (3 + 2 * c + 1) false then
      bbmSwapList st (3 + 2 * a) (3 + 2 * b) else st
    have hlen1 : st1.length = M := by unfold st1; split_ifs <;> simp [bbmSwapList_def, hlen]
    have hz0 : st1.getD 0 false = false := by
      unfold st1; split_ifs
      · rw [getD_bbmSwapList st (by omega) (by omega), applySwap_ne (by omega) (by omega)]
        exact dualRailEncode_anc0 x
      · exact dualRailEncode_anc0 x
    have hz1 : st1.getD 1 false = false := by
      unfold st1; split_ifs
      · rw [getD_bbmSwapList st (by omega) (by omega), applySwap_ne (by omega) (by omega)]
        exact dualRailEncode_anc1 x
      · exact dualRailEncode_anc1 x
    have hc1 : st1.getD (3 + 2 * c + 1) false = x.getD c false := by
      unfold st1; split_ifs
      · rw [getD_bbmSwapList st (by omega) (by omega), applySwap_ne (by omega) (by omega)]
        exact dualRailEncode_rail1 x hc
      · exact dualRailEncode_rail1 x hc
    have hcs2 := cswapAt_spec M 0 (3 + 2 * a + 1) (3 + 2 * c + 1) (3 + 2 * b + 1) 1
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) st1 hlen1 hz0 hz1
    simp only [compileGate, layersValid_append, evalLayers_append, hcs1.1, hcs1.2, hcs2.1, hcs2.2,
      true_and, hc1, UnivRevGate.eval_def]
    cases hx_c : x.getD c false
    · simp only [st1, st, dualRailEncode_rail1 x hc, hx_c, Bool.false_eq_true, ↓reduceIte]
    · simp only [st1, st, dualRailEncode_rail1 x hc, hx_c, ↓reduceIte]
      exact dualRailEncode_swapBits x ha hb hab
  | toffoli c₁ c₂ t =>
    simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨⟨⟨⟨hc1, hc2⟩, ht⟩, h12⟩, h1t⟩, h2t⟩
    set r1 := 3 + 2 * c₁ + 1
    set r2 := 3 + 2 * c₂ + 1
    set s1 := bbmSwapList st 1 r2
    set s2 := bbmSwapList s1 2 r1
    have hl1 : s1.length = M := by simp [s1, bbmSwapList_def, hlen]
    have hl2 : s2.length = M := by simp [s2, bbmSwapList_def, hl1]
    have hs1 := swapTwoLanes_spec M 1 r2 (by omega) (by omega) st hlen
    have hs2 := swapTwoLanes_spec M 2 r1 (by omega) (by omega) s1 hl1
    have hs2_0 : s2.getD 0 false = false := by
      rw [getD_bbmSwapList s1 (by omega) (by omega), applySwap_ne (by omega) (by omega),
        getD_bbmSwapList st (by omega) (by omega), applySwap_ne (by omega) (by omega)]
      exact dualRailEncode_anc0 x
    have hs2_1 : s2.getD 1 false = x.getD c₂ false := by
      rw [getD_bbmSwapList s1 (by omega) (by omega), applySwap_ne (by omega) (by omega),
        getD_bbmSwapList st (by omega) (by omega), show applySwap 1 r2 1 = r2 by simp [applySwap]]
      exact dualRailEncode_rail1 x hc2
    have hs2_2 : s2.getD 2 false = x.getD c₁ false := by
      rw [getD_bbmSwapList s1 (by omega) (by omega), show applySwap 2 r1 2 = r1 by simp [applySwap],
        getD_bbmSwapList st (by omega) (by omega), applySwap_ne (by omega) (by omega)]
      exact dualRailEncode_rail1 x hc1
    have hs2_r2 : s2.getD r2 false = false := by
      rw [getD_bbmSwapList s1 (by omega) (by omega), applySwap_ne (by omega) (by omega),
        getD_bbmSwapList st (by omega) (by omega),
        show applySwap 1 r2 r2 = 1 by simp [applySwap]]
      exact dualRailEncode_anc1 x
    have hs2_r1 : s2.getD r1 false = false := by
      rw [getD_bbmSwapList s1 (by omega) (by omega),
        show applySwap 2 r1 r1 = 2 by simp [applySwap],
        getD_bbmSwapList st (by omega) (by omega), applySwap_ne (by omega) (by omega)]
      exact dualRailEncode_anc2 x
    set b1 := x.getD c₁ false
    set b2 := x.getD c₂ false
    set s3 := (s2.set 0 (!b1 && b2)).set 1 (b1 && b2)
    have hl3 : s3.length = M := by simp [s3, hl2]
    have hsw_val : layerValid M (.switchAt 0) s2 := ⟨hl2, by omega, hs2_0⟩
    have hsw_ev : layerEval M (.switchAt 0) s2 = s3 := by
      simp only [layerEval_def, (by omega : 2 < M), ↓reduceIte, s3]
      rw [show s2.getD (0 + 1) false = b2 from hs2_1,
        show s2.getD (0 + 2) false = b1 from hs2_2]
    have hs3_r2 : s3.getD r2 false = false := by
      simp only [s3, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : 1 ≠ r2),
        List.getElem?_set_ne (by omega : 0 ≠ r2)]
      exact hs2_r2
    have hs3_r1 : s3.getD r1 false = false := by
      simp only [s3, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : 1 ≠ r1),
        List.getElem?_set_ne (by omega : 0 ≠ r1)]
      exact hs2_r1
    have hs3_1 : s3.getD 1 false = (b1 && b2) := by
      simp [s3, List.getD_eq_getElem?_getD, (by omega : 1 < s2.length)]
    have hcs := cswapAt_spec M r2 (3 + 2 * t) 1 (3 + 2 * t + 1) r1
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) s3 hl3 hs3_r2 hs3_r1
    set s4 := if b1 && b2 then bbmSwapList s3 (3 + 2 * t) (3 + 2 * t + 1) else s3
    have hs4_eq : evalLayers M (cswapAt r2 (3 + 2 * t) 1 (3 + 2 * t + 1) r1) s3 = s4 := by
      rw [hcs.2, hs3_1]
    have hl4 : s4.length = M := by unfold s4; split_ifs <;> simp [bbmSwapList_def, hl3]
    have hs4_0 : s4.getD 0 false = (!b1 && b2) := by
      unfold s4; split_ifs
      · rw [getD_bbmSwapList s3 (by omega) (by omega), applySwap_ne (by omega) (by omega)]
        simp [s3, List.getD_eq_getElem?_getD, (by omega : 0 < s2.length)]
      · simp [s3, List.getD_eq_getElem?_getD, (by omega : 0 < s2.length)]
    have hs4_1 : s4.getD 1 false = (b1 && b2) := by
      unfold s4; split_ifs
      · rw [getD_bbmSwapList s3 (by omega) (by omega), applySwap_ne (by omega) (by omega)]
        exact hs3_1
      · exact hs3_1
    have hs4_2 : s4.getD 2 false = b1 := by
      unfold s4; split_ifs
      · rw [getD_bbmSwapList s3 (by omega) (by omega), applySwap_ne (by omega) (by omega)]
        simp only [s3, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : 1 ≠ 2),
          List.getElem?_set_ne (by omega : 0 ≠ 2)]
        exact hs2_2
      · simp only [s3, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : 1 ≠ 2),
          List.getElem?_set_ne (by omega : 0 ≠ 2)]
        exact hs2_2
    have hinv_val : layerValid M (.invSwitchAt 0) s4 :=
      ⟨hl4, by omega, b2, by rw [hs4_0, hs4_2], by rw [hs4_1, hs4_2]⟩
    set s5 := if b1 && b2 then bbmSwapList s2 (3 + 2 * t) (3 + 2 * t + 1) else s2
    have hinv_ev : layerEval M (.invSwitchAt 0) s4 = s5 := by
      simp only [layerEval_def, (by omega : 2 < M), ↓reduceIte]
      apply list_eq_of_getD (by unfold s5; split_ifs <;> simp [bbmSwapList_def, hl4, hl2])
      intro k hk
      have hkM : k < M := by simpa only [List.length_set, hl4] using hk
      have hor : ((!b1 && b2) || (b1 && b2)) = b2 := by cases b1 <;> cases b2 <;> rfl
      rcases k with _ | _ | k'
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : 1 ≠ 0),
          List.getElem?_set_self (by omega : 0 < s4.length), Option.getD_some]
        change false = s5.getD 0 false
        unfold s5; split_ifs
        · rw [getD_bbmSwapList s2 (by omega) (by omega), applySwap_ne (by omega) (by omega), hs2_0]
        · exact hs2_0.symm
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_set_self (by simp [hl4]; omega : 1 < (s4.set 0 false).length),
          Option.getD_some]
        change (s4.getD 0 false || s4.getD 1 false) = s5.getD 1 false
        rw [hs4_0, hs4_1, hor]
        unfold s5; split_ifs
        · rw [getD_bbmSwapList s2 (by omega) (by omega), applySwap_ne (by omega) (by omega), hs2_1]
        · exact hs2_1.symm
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : 1 ≠ k' + 2),
          List.getElem?_set_ne (by omega : 0 ≠ k' + 2)]
        change s4.getD (k' + 2) false = s5.getD (k' + 2) false
        unfold s4 s5; split_ifs
        · rw [getD_bbmSwapList s3 (by omega) (by omega), getD_bbmSwapList s2 (by omega) (by omega)]
          have hne0 : applySwap (3 + 2 * t) (3 + 2 * t + 1) (k' + 2) ≠ 0 := by
            unfold applySwap; split_ifs <;> omega
          have hne1 : applySwap (3 + 2 * t) (3 + 2 * t + 1) (k' + 2) ≠ 1 := by
            unfold applySwap; split_ifs <;> omega
          simp [s3, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne1),
            List.getElem?_set_ne (Ne.symm hne0)]
        · simp [s3, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : 1 ≠ k' + 2),
            List.getElem?_set_ne (by omega : 0 ≠ k' + 2)]
    have hl5 : s5.length = M := by unfold s5; split_ifs <;> simp [bbmSwapList_def, hl2]
    have hb2 := swapTwoLanes_spec M 2 r1 (by omega) (by omega) s5 hl5
    set s6 := bbmSwapList s5 2 r1
    have hl6 : s6.length = M := by simp [s6, bbmSwapList_def, hl5]
    have hb1 := swapTwoLanes_spec M 1 r2 (by omega) (by omega) s6 hl6
    have hs1_eq : evalLayers M (swapTwoLanes 1 r2) st = s1 := hs1.2
    have hs2_eq : evalLayers M (swapTwoLanes 2 r1) s1 = s2 := hs2.2
    change layersValid M
        (swapTwoLanes 1 r2 ++ swapTwoLanes 2 r1 ++ [.switchAt 0] ++
          cswapAt r2 (3 + 2 * t) 1 (3 + 2 * t + 1) r1 ++ [.invSwitchAt 0] ++
          swapTwoLanes 2 r1 ++ swapTwoLanes 1 r2) st ∧
      evalLayers M
        (swapTwoLanes 1 r2 ++ swapTwoLanes 2 r1 ++ [.switchAt 0] ++
          cswapAt r2 (3 + 2 * t) 1 (3 + 2 * t + 1) r1 ++ [.invSwitchAt 0] ++
          swapTwoLanes 2 r1 ++ swapTwoLanes 1 r2) st =
        dualRailEncode (UnivRevGate.eval (.toffoli c₁ c₂ t) x)
    simp only [layersValid_append, evalLayers_append, hs1.1, hs1_eq, hs2.1, hs2_eq,
      layersValid_nil, layersValid_cons, evalLayers_nil, evalLayers_cons, hsw_val, hsw_ev, hcs.1,
        hs4_eq, hinv_val, hinv_ev,
      hb2.1, hb2.2, hb1.1, hb1.2, hl3, hl5, true_and]
    simp only [UnivRevGate.eval_def, s6, s5]
    cases hb : (b1 && b2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bbmSwapList_involutive s1 (by omega) (by omega),
        bbmSwapList_involutive st (by omega) (by omega)]
    · simp only [↓reduceIte]
      rw [bbmSwapList_conj s1 (by omega) (by omega) (by omega) (by omega),
        applySwap_ne (by omega) (by omega), applySwap_ne (by omega) (by omega),
        bbmSwapList_conj st (by omega) (by omega) (by omega) (by omega),
        applySwap_ne (by omega) (by omega), applySwap_ne (by omega) (by omega)]
      exact dualRailEncode_toggleBit x ht

/-- **Full Circuit Compilation Theorem**: for any well-formed universal reversible circuit `gs` on
`x.length` wires, `compileCircuit gs` is non-empty, satisfies `layersValid`, and evaluates
`evalRevCircuit gs x` on dual-rail encoded inputs. -/
theorem compileCircuit_spec (gs : List UnivRevGate) (x : List Bool)
    (hwf : UnivRevCircuitWF x.length gs = true) :
    1 ≤ (compileCircuit gs).length ∧
    layersValid (2 * x.length + 3) (compileCircuit gs) (dualRailEncode x) ∧
    evalLayers (2 * x.length + 3) (compileCircuit gs) (dualRailEncode x) =
      dualRailEncode (evalRevCircuit gs x) := by
  cases gs with
  | nil =>
    simp [compileCircuit, evalRevCircuit_def, layersValid_nil, layersValid_cons, layerValid_def,
      evalLayers_nil, evalLayers_cons, layerEval_def]
  | cons g rest =>
    suffices h : ∀ (l : List UnivRevGate) (y : List Bool),
        UnivRevCircuitWF y.length l = true →
        layersValid (2 * y.length + 3) (l.flatMap compileGate) (dualRailEncode y) ∧
        evalLayers (2 * y.length + 3) (l.flatMap compileGate) (dualRailEncode y) =
          dualRailEncode (evalRevCircuit l y) by
      have hne : 1 ≤ ((g :: rest).flatMap compileGate).length := by
        simp only [List.flatMap_cons, List.length_append]
        have hc_pos : ∀ a₀ x c y a₁, 1 ≤ (cswapAt a₀ x c y a₁).length := by
          intro a₀ x c y a₁; simp [cswapAt, fredkin5Layers]; omega
        cases g with
        | not _ => simp [compileGate]
        | cnot c t =>
          have := hc_pos 0 (3 + 2 * t) (3 + 2 * c + 1) (3 + 2 * t + 1) 1
          simp only [compileGate]; omega
        | fredkin c a b =>
          have := hc_pos 0 (3 + 2 * a) (3 + 2 * c + 1) (3 + 2 * b) 1
          simp only [compileGate, List.length_append]; omega
        | toffoli _ _ _ => simp [compileGate]; omega
      have hmain := h (g :: rest) x hwf
      exact ⟨by simpa [compileCircuit] using hne, by simpa [compileCircuit] using hmain.1,
        by simpa [compileCircuit] using hmain.2⟩
    intro l
    induction l with
    | nil =>
      intro y _
      simp [evalRevCircuit_def, layersValid_nil, evalLayers_nil]
    | cons hd tl ih =>
      intro y hwf'
      simp only [UnivRevCircuitWF_def, List.all_cons, Bool.and_eq_true] at hwf'
      have hhd := compileGate_spec hd y hwf'.1
      have htl := ih (hd.eval y) (by
        simp only [UnivRevCircuitWF_def]; rw [UnivRevGate.length_eval]; exact hwf'.2)
      simp only [UnivRevGate.length_eval] at htl
      simp only [List.flatMap_cons, layersValid_append, evalLayers_append, evalRevCircuit_def,
        List.foldl_cons, hhd.1, hhd.2, true_and]
      exact htl

/-- Multi-iteration compilation theorem: `k` iterations of `compileCircuit gs` preserve validity
and track `k` iterations of `evalRevCircuit gs` on dual-rail encoded inputs. -/
theorem compileCircuit_iter (gs : List UnivRevGate) (x : List Bool)
    (hwf : UnivRevCircuitWF x.length gs = true) (k : ℕ) :
    (evalLayers (2 * x.length + 3) (compileCircuit gs))^[k] (dualRailEncode x) =
      dualRailEncode ((evalRevCircuit gs)^[k] x) ∧
    layersValid (2 * x.length + 3) (compileCircuit gs)
      ((evalLayers (2 * x.length + 3) (compileCircuit gs))^[k] (dualRailEncode x)) := by
  have hlen_iter : ∀ m, ((evalRevCircuit gs)^[m] x).length = x.length := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', length_evalRevCircuit, ih]
  induction k with
  | zero =>
    exact ⟨rfl, (compileCircuit_spec gs x hwf).2.1⟩
  | succ k ih =>
    have hstep := compileCircuit_spec gs ((evalRevCircuit gs)^[k] x)
      (by rw [hlen_iter k]; exact hwf)
    have hstep' := compileCircuit_spec gs ((evalRevCircuit gs)^[k + 1] x)
      (by rw [hlen_iter (k + 1)]; exact hwf)
    rw [hlen_iter k] at hstep
    rw [hlen_iter (k + 1)] at hstep'
    have heq : (evalLayers (2 * x.length + 3) (compileCircuit gs))^[k + 1] (dualRailEncode x) =
        dualRailEncode ((evalRevCircuit gs)^[k + 1] x) := by
      rw [Function.iterate_succ_apply', ih.1, hstep.2.2, Function.iterate_succ_apply']
    exact ⟨heq, heq ▸ hstep'.2.1⟩

theorem dualRailEncode_def (x : List Bool) :
    dualRailEncode x = [false, false, false] ++ x.flatMap (fun b => [!b, b]) := rfl

theorem applySwap_def (u v k : ℕ) :
    applySwap u v k = if k = u then v else if k = v then u else k := rfl

theorem bubbleRight_zero (i : ℕ) : bubbleRight i 0 = [] := rfl

theorem bubbleRight_succ (i d : ℕ) :
    bubbleRight i (d + 1) = .swapAt i :: bubbleRight (i + 1) d := rfl

theorem swapTwoLanes_def (i j : ℕ) :
    swapTwoLanes i j =
      if i < j then bubbleRight i (j - i) ++ (bubbleRight i (j - i - 1)).reverse
      else if j < i then bubbleRight j (i - j) ++ (bubbleRight j (i - j - 1)).reverse
      else [] := rfl

theorem compileCircuit_def (gs : List UnivRevGate) :
    compileCircuit gs = if gs.isEmpty then [.delayAll] else gs.flatMap compileGate := rfl

end Papers.arxiv_2112_11607
