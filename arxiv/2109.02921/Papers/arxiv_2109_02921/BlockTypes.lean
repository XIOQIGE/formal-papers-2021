/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Lukoťka, "Circular flow number of
   Goldberg snarks", arXiv:2109.02921, https://arxiv.org/abs/2109.02921, DOI:
   https://doi.org/10.1016/j.disc.2023.113792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02921.SwapEngine

/-!
# Classification of All 84 Block Types (`Claim 10`) and Elimination of `D_3` (`Claim 11`)

This module proves:
* **`Claim 10`** (`exists_hasPreBlockType`, `exists_hasBlockType`): every block of `H_{2k+1}`
  under an optimal maximal cut `(b, S)` with `φ(b) < 4 + 1/(k+1)` has one of the 84 block types
  from `Figures 3--5` (plus twists and reverses), including all external
  constraints of `H_2` (`gp, an, fn ∉ S`).
* **`Claim 11`** (`not_hasBlockType_D3`, `not_hasBlockType_D3_rev`, `exists_survivingBlockType`):
  no block has type `D_3` or `D_3^T`.

It also exports the 2-block window contradiction tree `Win2Contra` and its soundness theorem
`evalWin2Contra_contra` for use in discharging claims (`DischargingClaims`).
-/

public section

namespace Papers.arxiv_2109_02921

open Finset Set Graph
open scoped Graph

/-! ### Window Contradiction Trees (`Win1Contra`, `Win2Contra`) and Compatibility Helpers -/

section WindowContras

/-- Two-block window colouring constructed from left block `c0` and right block `c1`. -/
@[expose] def mkWinCol (c0 c1 : BlockSlot → Bool) : BlockSlot × Bool → Bool
  | (s, false) => c0 s
  | (s, true) => c1 s

theorem winColors_mkWinCol {k : ℕ} (b : ReducedVertex k → ℤ) (i : ZMod (2 * k + 1)) :
    WinColors (mkWinCol (blockColoringOf b i) (blockColoringOf b (i + 1))) b i := by
  rw [winColors_def]
  rintro ⟨s, _ | _⟩ <;> rfl

/-- Map an `ExtSlot` of block `i` into its `WinEnd` in window `(i, i + 1)`. -/
@[expose] def extSlotToWinEnd : ExtSlot → WinEnd
  | .bp => .bp | .gp => .gp | .an => .blk .a true | .fn => .blk .f true

@[simp] theorem extSlotToWinEnd_toVertex {k : ℕ} (i : ZMod (2 * k + 1)) (e : ExtSlot) :
    (extSlotToWinEnd e).toVertex i = e.toVertex i := by
  cases e <;> rfl

/-- Single-block `Lemma 5` check inspecting only vertices in block `i`. -/
@[expose] def checkWinLB1 (c0 : BlockSlot → Bool) (knownS : WinEnd → Option Bool) : Bool :=
  winEdgeSpecs.any fun p ↦
    (match p.2.2.1 with
      | .blk s false => checkEndpointLB (mkWinCol c0 c0) knownS (.blk s false) p.2.2.2
      | _ => false) ||
    (match p.2.2.2 with
      | .blk s false => checkEndpointLB (mkWinCol c0 c0) knownS (.blk s false) p.2.2.1
      | _ => false)

private theorem checkEndpointLB_blk_false (c0 c1 c1' : BlockSlot → Bool)
    (knownS : WinEnd → Option Bool) (s : BlockSlot) (v : WinEnd) :
    checkEndpointLB (mkWinCol c0 c1) knownS (.blk s false) v =
      checkEndpointLB (mkWinCol c0 c1') knownS (.blk s false) v := by
  rw [checkEndpointLB_def, checkEndpointLB_def]
  cases knownS (.blk s false) with
  | none => rfl
  | some b1 =>
    cases knownS v with
    | none => cases b1 <;> rfl
    | some b2 => cases b1 <;> cases b2 <;> rfl

private theorem checkWinLB1_implies_checkWinLB (c0 c1 : BlockSlot → Bool)
    (knownS : WinEnd → Option Bool) (h : checkWinLB1 c0 knownS = true) :
    checkWinLB (mkWinCol c0 c1) knownS = true := by
  simp only [checkWinLB1, List.any_eq_true, Bool.or_eq_true] at h
  rw [checkWinLB_def, List.any_eq_true]
  obtain ⟨p, hp, h1 | h2⟩ := h
  · refine ⟨p, hp, ?_⟩
    rw [Bool.or_eq_true]; left
    cases hq : p.2.2.1 with
    | blk s r =>
      cases r
      · simpa [hq, checkEndpointLB_blk_false c0 c1 c0] using h1
      · simp [hq] at h1
    | center | bp | gp | an2 | fn2 => simp [hq] at h1
  · refine ⟨p, hp, ?_⟩
    rw [Bool.or_eq_true]; right
    cases hq : p.2.2.2 with
    | blk s r =>
      cases r
      · simpa [hq, checkEndpointLB_blk_false c0 c1 c0] using h2
      · simp [hq] at h2
    | center | bp | gp | an2 | fn2 => simp [hq] at h2

private theorem checkWinAddSwap_indep_c1 (c0 c1 : BlockSlot → Bool)
    (knownS : WinEnd → Option Bool) {T : List (BlockSlot × Bool)}
    (hT : T.all (fun p ↦ !p.2) = true) :
    checkWinAddSwap (mkWinCol c0 c1) knownS T = checkWinAddSwap (mkWinCol c0 c0) knownS T := by
  have hsum : (T.map fun p ↦ if mkWinCol c0 c1 p then (1 : ℤ) else -1) =
      T.map fun p ↦ if mkWinCol c0 c0 p then (1 : ℤ) else -1 := by
    refine List.map_congr_left fun p hp ↦ ?_
    have hr : p.2 = false := by simpa using List.all_eq_true.mp hT p hp
    cases p with | mk s r => cases hr; rfl
  rw [checkWinAddSwap_def, checkWinAddSwap_def, hsum]

private theorem checkWinSubSwap_indep_c1 (c0 c1 : BlockSlot → Bool)
    (knownS : WinEnd → Option Bool) {T : List (BlockSlot × Bool)}
    (hT : T.all (fun p ↦ !p.2) = true) :
    checkWinSubSwap (mkWinCol c0 c1) knownS T = checkWinSubSwap (mkWinCol c0 c0) knownS T := by
  have hsum : (T.map fun p ↦ if mkWinCol c0 c1 p then (1 : ℤ) else -1) =
      T.map fun p ↦ if mkWinCol c0 c0 p then (1 : ℤ) else -1 := by
    refine List.map_congr_left fun p hp ↦ ?_
    have hr : p.2 = false := by simpa using List.all_eq_true.mp hT p hp
    cases p with | mk s r => cases hr; rfl
  rw [checkWinSubSwap_def, checkWinSubSwap_def, hsum]

/-- Single-block decision-tree contradiction witness for `Claim 10`. -/
inductive Win1Contra
  | lb
  | isoS (C : List (BlockSlot × Bool))
  | isoU (C : List (BlockSlot × Bool))
  | addSwap (T : List (BlockSlot × Bool))
  | subSwapLB (T : List (BlockSlot × Bool))
  | subSwapIsoS (T C : List (BlockSlot × Bool))
  | subSwapIsoU (T C : List (BlockSlot × Bool))
  | splitExt (e : ExtSlot) (wT wF : Win1Contra)
  deriving Repr

/-- Decidable verifier for `Win1Contra`. -/
@[expose] def evalWin1Contra (w : Win1Contra) (c0 : BlockSlot → Bool)
    (knownS : WinEnd → Option Bool) : Bool :=
  match w with
  | .lb => checkWinLB1 c0 knownS
  | .isoS C => checkWinIsoS knownS C
  | .isoU C => checkWinIsoU knownS C
  | .addSwap T => T.all (fun p ↦ !p.2) && checkWinAddSwap (mkWinCol c0 c0) knownS T
  | .subSwapLB T => T.all (fun p ↦ !p.2) &&
      checkWinSubSwap (mkWinCol c0 c0) knownS T && checkWinLB1 c0 (updateSubKnown knownS T)
  | .subSwapIsoS T C => T.all (fun p ↦ !p.2) &&
      checkWinSubSwap (mkWinCol c0 c0) knownS T && checkWinIsoS (updateSubKnown knownS T) C
  | .subSwapIsoU T C => T.all (fun p ↦ !p.2) &&
      checkWinSubSwap (mkWinCol c0 c0) knownS T && checkWinIsoU (updateSubKnown knownS T) C
  | .splitExt e wT wF =>
      let we := extSlotToWinEnd e
      let kT (x : WinEnd) := if x == we then some true else knownS x
      let kF (x : WinEnd) := if x == we then some false else knownS x
      evalWin1Contra wT c0 kT && evalWin1Contra wF c0 kF

private theorem winKnows_updExt {k : ℕ} {S : Set (ReducedVertex k)} {i : ZMod (2 * k + 1)}
    {knownS : WinEnd → Option Bool} (hkS : WinKnows knownS S i) (e : ExtSlot) (v₀ : Bool)
    (he : e.toVertex i ∈ S ↔ v₀ = true) :
    WinKnows (fun x ↦ if x == extSlotToWinEnd e then some v₀ else knownS x) S i := by
  rw [winKnows_def] at hkS ⊢
  intro w v hw
  by_cases h : w == extSlotToWinEnd e
  · simp only [h, ↓reduceIte, Option.some.injEq] at hw
    rw [beq_iff_eq.mp h, extSlotToWinEnd_toVertex, ← hw]
    exact he
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hw
    exact hkS w v hw

private theorem evalWin1Contra_contra {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {c0 : BlockSlot → Bool} (hcol0 : ∀ s, blockColoringOf b i s = c0 s)
    {knownS : WinEnd → Option Bool} (hkS : WinKnows knownS S i)
    (w : Win1Contra) (hw : evalWin1Contra w c0 knownS = true) : False := by
  obtain ⟨hb, hval, hS_cut, hS_eq, hc, hS_conn, hS_max⟩ := (isOptimalMaximalCut_def b S).mp hcut
  have hc0_eq : c0 = blockColoringOf b i := funext fun s ↦ (hcol0 s).symm
  let col := mkWinCol (blockColoringOf b i) (blockColoringOf b (i + 1))
  have hcol : WinColors col b i := winColors_mkWinCol b i
  induction w generalizing knownS with
  | lb =>
    have h1 := checkWinLB1_implies_checkWinLB c0 (blockColoringOf b (i + 1)) knownS hw
    rw [hc0_eq] at h1
    exact winLB_contra hk hb hS_cut hS_eq Relation.ReflTransGen.refl hcol hkS h1
  | isoS C =>
    exact winIsoS_contra hk hb hval hS_cut hS_eq Relation.ReflTransGen.refl hc hkS hw
  | isoU C =>
    exact winIsoU_contra hk hb hval hS_cut hS_eq Relation.ReflTransGen.refl hkS hw
  | addSwap T =>
    simp only [evalWin1Contra, Bool.and_eq_true] at hw
    have h1 := checkWinAddSwap_indep_c1 c0 (blockColoringOf b (i + 1)) knownS hw.1 |>.trans hw.2
    rw [hc0_eq] at h1
    exact winAddSwap_contra hk hcut hcol hkS h1
  | subSwapLB T =>
    simp only [evalWin1Contra, Bool.and_eq_true] at hw
    have h1 := checkWinSubSwap_indep_c1 c0 (blockColoringOf b (i + 1)) knownS hw.1.1 |>.trans
      hw.1.2
    have h2 := checkWinLB1_implies_checkWinLB c0 (blockColoringOf b (i + 1))
      (updateSubKnown knownS T) hw.2
    rw [hc0_eq] at h1 h2
    exact winSubSwapLB_contra hk hb hS_cut hS_eq Relation.ReflTransGen.refl hc hcol hkS h1 h2
  | subSwapIsoS T C =>
    simp only [evalWin1Contra, Bool.and_eq_true] at hw
    have h1 := checkWinSubSwap_indep_c1 c0 (blockColoringOf b (i + 1)) knownS hw.1.1 |>.trans
      hw.1.2
    rw [hc0_eq] at h1
    exact winSubSwapIsoS_contra hk hb hval hS_cut hS_eq Relation.ReflTransGen.refl hc hcol hkS
      h1 hw.2
  | subSwapIsoU T C =>
    simp only [evalWin1Contra, Bool.and_eq_true] at hw
    have h1 := checkWinSubSwap_indep_c1 c0 (blockColoringOf b (i + 1)) knownS hw.1.1 |>.trans
      hw.1.2
    rw [hc0_eq] at h1
    exact winSubSwapIsoU_contra hk hb hval hS_cut hS_eq Relation.ReflTransGen.refl hc hcol hkS
      h1 hw.2
  | splitExt e wT wF ihT ihF =>
    simp only [evalWin1Contra, Bool.and_eq_true] at hw
    by_cases he : e.toVertex i ∈ S
    · exact ihT (winKnows_updExt hkS e true ⟨fun _ ↦ rfl, fun _ ↦ he⟩) hw.1
    · exact ihF (winKnows_updExt hkS e false ⟨fun h ↦ absurd h he, fun h ↦ absurd h
        Bool.false_ne_true⟩) hw.2

/-- Two-block window decision-tree contradiction witness for `H_2`, `D_3`, and discharging. -/
inductive Win2Contra
  | lb
  | path3 (u v w : BlockSlot × Bool)
  | tree7 (X : List (BlockSlot × Bool))
  | isoS (C : List (BlockSlot × Bool))
  | isoU (C : List (BlockSlot × Bool))
  | addSwap (T : List (BlockSlot × Bool))
  | subSwapLB (T : List (BlockSlot × Bool))
  | subSwapIsoS (T C : List (BlockSlot × Bool))
  | subSwapIsoU (T C : List (BlockSlot × Bool))
  | splitOuter (w : WinEnd) (wT wF : Win2Contra)
  deriving Repr

/-- Decidable verifier for `Win2Contra`. -/
@[expose] def evalWin2Contra (w : Win2Contra) (col : BlockSlot × Bool → Bool)
    (knownS : WinEnd → Option Bool) : Bool :=
  match w with
  | .lb => checkWinLB col knownS
  | .path3 u v x => checkWinPath3 col u v x
  | .tree7 X => checkWinTree7 col X
  | .isoS C => checkWinIsoS knownS C
  | .isoU C => checkWinIsoU knownS C
  | .addSwap T => checkWinAddSwap col knownS T
  | .subSwapLB T => checkWinSubSwap col knownS T && checkWinLB col (updateSubKnown knownS T)
  | .subSwapIsoS T C => checkWinSubSwap col knownS T && checkWinIsoS (updateSubKnown knownS T) C
  | .subSwapIsoU T C => checkWinSubSwap col knownS T && checkWinIsoU (updateSubKnown knownS T) C
  | .splitOuter x wT wF =>
      let kT (z : WinEnd) := if z == x then some true else knownS z
      let kF (z : WinEnd) := if z == x then some false else knownS z
      evalWin2Contra wT col kT && evalWin2Contra wF col kF

private theorem winKnows_updWinEnd {k : ℕ} {S : Set (ReducedVertex k)} {i : ZMod (2 * k + 1)}
    {knownS : WinEnd → Option Bool} (hkS : WinKnows knownS S i) (x : WinEnd) (v₀ : Bool)
    (hx : x.toVertex i ∈ S ↔ v₀ = true) :
    WinKnows (fun z ↦ if z == x then some v₀ else knownS z) S i := by
  rw [winKnows_def] at hkS ⊢
  intro w v hw
  by_cases h : w == x
  · simp only [h, ↓reduceIte, Option.some.injEq] at hw
    rw [beq_iff_eq.mp h, ← hw]
    exact hx
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hw
    exact hkS w v hw

/-- Soundness of `evalWin2Contra`: any true `Win2Contra` certificate on a realized 2-block window
gives `False`. -/
theorem evalWin2Contra_contra {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {col : BlockSlot × Bool → Bool} (hcol : WinColors col b i)
    {knownS : WinEnd → Option Bool} (hkS : WinKnows knownS S i)
    (w : Win2Contra) (hw : evalWin2Contra w col knownS = true) : False := by
  obtain ⟨hb, hval, hS_cut, hS_eq, hc, hS_conn, hS_max⟩ := (isOptimalMaximalCut_def b S).mp hcut
  induction w generalizing knownS with
  | lb => exact winLB_contra hk hb hS_cut hS_eq Relation.ReflTransGen.refl hcol hkS hw
  | path3 u v x => exact winPath3_contra hk hb hval hcol hw
  | tree7 X => exact winTree7_contra hk hb hval hcol hw
  | isoS C => exact winIsoS_contra hk hb hval hS_cut hS_eq Relation.ReflTransGen.refl hc hkS hw
  | isoU C => exact winIsoU_contra hk hb hval hS_cut hS_eq Relation.ReflTransGen.refl hkS hw
  | addSwap T => exact winAddSwap_contra hk hcut hcol hkS hw
  | subSwapLB T =>
    simp only [evalWin2Contra, Bool.and_eq_true] at hw
    exact winSubSwapLB_contra hk hb hS_cut hS_eq Relation.ReflTransGen.refl hc hcol hkS hw.1 hw.2
  | subSwapIsoS T C =>
    simp only [evalWin2Contra, Bool.and_eq_true] at hw
    exact winSubSwapIsoS_contra hk hb hval hS_cut hS_eq Relation.ReflTransGen.refl hc hcol hkS
      hw.1 hw.2
  | subSwapIsoU T C =>
    simp only [evalWin2Contra, Bool.and_eq_true] at hw
    exact winSubSwapIsoU_contra hk hb hval hS_cut hS_eq Relation.ReflTransGen.refl hc hcol hkS
      hw.1 hw.2
  | splitOuter x wT wF ihT ihF =>
    simp only [evalWin2Contra, Bool.and_eq_true] at hw
    by_cases hx : x.toVertex i ∈ S
    · exact ihT (winKnows_updWinEnd hkS x true ⟨fun _ ↦ rfl, fun _ ↦ hx⟩) hw.1
    · exact ihF (winKnows_updWinEnd hkS x false ⟨fun h ↦ absurd h hx, fun h ↦ absurd h
        Bool.false_ne_true⟩) hw.2

/-- 2-block window colouring for pair `(L, R)`. -/
@[expose] def pairWinCol (L R : BlockType) : BlockSlot × Bool → Bool
  | (s, false) => L.col s
  | (s, true) => R.col s

/-- 2-block window `S`-knowledge table for pair `(L, R)` using `preExtReq` or `extReq`. -/
@[expose] def pairWinKnown (useExt : Bool) (L R : BlockType) : WinEnd → Option Bool
  | .center => some true
  | .blk s false => some (L.inS s)
  | .blk s true => some (R.inS s)
  | .bp => if useExt then L.extReq .bp else L.preExtReq .bp
  | .gp => if useExt then L.extReq .gp else L.preExtReq .gp
  | .an2 => if useExt then R.extReq .an else R.preExtReq .an
  | .fn2 => if useExt then R.extReq .fn else R.preExtReq .fn

/-- Compatibility of an adjacent pair `(L, R)` on shared boundary edges and external constraints. -/
@[expose] def pairCompat (useExt : Bool) (L R : BlockType) : Bool :=
  let le := if useExt then L.extReq else L.preExtReq
  let re := if useExt then R.extReq else R.preExtReq
  (match le .an with | some v => R.inS .a == v | none => true) &&
  (match le .fn with | some v => R.inS .f == v | none => true) &&
  (match re .bp with | some v => L.inS .b == v | none => true) &&
  (match re .gp with | some v => L.inS .g == v | none => true) &&
  (if L.inS .b != R.inS .a then (L.inS .b == L.col .b) && (R.inS .a == R.col .a) else true) &&
  (if L.inS .g != R.inS .f then (L.inS .g == L.col .g) && (R.inS .f == R.col .f) else true)

theorem winColors_pairWinCol {k : ℕ} {b : ReducedVertex k → ℤ} {S : Set (ReducedVertex k)}
    {i : ZMod (2 * k + 1)} {L R : BlockType}
    (hL : HasPreBlockType b S i L) (hR : HasPreBlockType b S (i + 1) R) :
    WinColors (pairWinCol L R) b i := by
  have hL1 := ((hasPreBlockType_def b S i L).mp hL).1
  have hR1 := ((hasPreBlockType_def b S (i + 1) R).mp hR).1
  rw [winColors_def]
  rintro ⟨s, _ | _⟩
  · exact hL1 s
  · exact hR1 s

theorem winKnows_prePairWinKnown {k : ℕ} {b : ReducedVertex k → ℤ} {S : Set (ReducedVertex k)}
    (hcut : IsOptimalMaximalCut b S) {i : ZMod (2 * k + 1)} {L R : BlockType}
    (hL : HasPreBlockType b S i L) (hR : HasPreBlockType b S (i + 1) R) :
    WinKnows (pairWinKnown false L R) S i := by
  have hc : ReducedVertex.center ∈ S := ((isOptimalMaximalCut_def b S).mp hcut).2.2.2.2.1
  obtain ⟨_, hLs, hLe⟩ := (hasPreBlockType_def b S i L).mp hL
  obtain ⟨_, hRs, hRe⟩ := (hasPreBlockType_def b S (i + 1) R).mp hR
  rw [winKnows_def]
  intro w v hw
  cases w with
  | center =>
    simp only [pairWinKnown, Option.some.injEq] at hw
    rw [← hw]; exact ⟨fun _ ↦ rfl, fun _ ↦ hc⟩
  | blk s r =>
    cases r <;> simp only [pairWinKnown, Option.some.injEq] at hw
    · rw [← hw]; exact hLs s
    · rw [← hw]; exact hRs s
  | bp => exact hLe .bp v hw
  | gp => exact hLe .gp v hw
  | an2 =>
    have he : ReducedVertex.block .a ((i + 1) + 1) ∈ S ↔ v = true := hRe .an v hw
    change ReducedVertex.block .a (i + 2) ∈ S ↔ v = true
    rwa [add_assoc, one_add_one_eq_two] at he
  | fn2 =>
    have he : ReducedVertex.block .f ((i + 1) + 1) ∈ S ↔ v = true := hRe .fn v hw
    change ReducedVertex.block .f (i + 2) ∈ S ↔ v = true
    rwa [add_assoc, one_add_one_eq_two] at he

theorem winKnows_extPairWinKnown {k : ℕ} {b : ReducedVertex k → ℤ} {S : Set (ReducedVertex k)}
    (hcut : IsOptimalMaximalCut b S) {i : ZMod (2 * k + 1)} {L R : BlockType}
    (hL : HasBlockType b S i L) (hR : HasBlockType b S (i + 1) R) :
    WinKnows (pairWinKnown true L R) S i := by
  have hc : ReducedVertex.center ∈ S := ((isOptimalMaximalCut_def b S).mp hcut).2.2.2.2.1
  obtain ⟨_, hLs, hLe⟩ := (hasBlockType_def b S i L).mp hL
  obtain ⟨_, hRs, hRe⟩ := (hasBlockType_def b S (i + 1) R).mp hR
  rw [winKnows_def]
  intro w v hw
  cases w with
  | center =>
    simp only [pairWinKnown, Option.some.injEq] at hw
    rw [← hw]; exact ⟨fun _ ↦ rfl, fun _ ↦ hc⟩
  | blk s r =>
    cases r <;> simp only [pairWinKnown, Option.some.injEq] at hw
    · rw [← hw]; exact hLs s
    · rw [← hw]; exact hRs s
  | bp => exact hLe .bp v hw
  | gp => exact hLe .gp v hw
  | an2 =>
    have he : ReducedVertex.block .a ((i + 1) + 1) ∈ S ↔ v = true := hRe .an v hw
    change ReducedVertex.block .a (i + 2) ∈ S ↔ v = true
    rwa [add_assoc, one_add_one_eq_two] at he
  | fn2 =>
    have he : ReducedVertex.block .f ((i + 1) + 1) ∈ S ↔ v = true := hRe .fn v hw
    change ReducedVertex.block .f (i + 2) ∈ S ↔ v = true
    rwa [add_assoc, one_add_one_eq_two] at he

private theorem beq_of_iff_true {a b : Bool} (h : a = true ↔ b = true) : (b == a) = true := by
  cases a <;> cases b <;> simp_all

private theorem match_req_eq_true (req : Option Bool) (x : Bool) :
    (∀ v : Bool, req = some v → (x = true ↔ v = true)) →
    (match req with | some v => x == v | none => true) = true := by
  intro hreq
  cases req with
  | none => rfl
  | some v => exact beq_of_iff_true (hreq v rfl).symm

private theorem pairCompat_aux {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    (useExt : Bool) {L R : BlockType}
    (hcol : WinColors (pairWinCol L R) b i)
    (hkS : WinKnows (pairWinKnown useExt L R) S i)
    (han : ∀ v, (if useExt then L.extReq else L.preExtReq) .an = some v →
      (ReducedVertex.block .a (i + 1) ∈ S ↔ v = true))
    (hfn : ∀ v, (if useExt then L.extReq else L.preExtReq) .fn = some v →
      (ReducedVertex.block .f (i + 1) ∈ S ↔ v = true))
    (hbp : ∀ v, (if useExt then R.extReq else R.preExtReq) .bp = some v →
      (ReducedVertex.block .b i ∈ S ↔ v = true))
    (hgp : ∀ v, (if useExt then R.extReq else R.preExtReq) .gp = some v →
      (ReducedVertex.block .g i ∈ S ↔ v = true))
    (hLa : ReducedVertex.block .a (i + 1) ∈ S ↔ R.inS .a = true)
    (hLf : ReducedVertex.block .f (i + 1) ∈ S ↔ R.inS .f = true)
    (hLb : ReducedVertex.block .b i ∈ S ↔ L.inS .b = true)
    (hLg : ReducedVertex.block .g i ∈ S ↔ L.inS .g = true) :
    pairCompat useExt L R = true := by
  have c_an : (match (if useExt then L.extReq else L.preExtReq) .an with
      | some v => R.inS .a == v | none => true) = true :=
    match_req_eq_true _ _ fun v hv ↦ hLa.symm.trans (han v hv)
  have c_fn : (match (if useExt then L.extReq else L.preExtReq) .fn with
      | some v => R.inS .f == v | none => true) = true :=
    match_req_eq_true _ _ fun v hv ↦ hLf.symm.trans (hfn v hv)
  have c_bp : (match (if useExt then R.extReq else R.preExtReq) .bp with
      | some v => L.inS .b == v | none => true) = true :=
    match_req_eq_true _ _ fun v hv ↦ hLb.symm.trans (hbp v hv)
  have c_gp : (match (if useExt then R.extReq else R.preExtReq) .gp with
      | some v => L.inS .g == v | none => true) = true :=
    match_req_eq_true _ _ fun v hv ↦ hLg.symm.trans (hgp v hv)
  have c_ba : (if L.inS .b != R.inS .a then
      (L.inS .b == L.col .b) && (R.inS .a == R.col .a) else true) = true := by
    by_contra hbad
    have hlb : checkWinLB (pairWinCol L R) (pairWinKnown useExt L R) = true := by
      rw [checkWinLB_def, List.any_eq_true]
      refine ⟨(.ba, 0, .blk .b false, .blk .a true), by decide, ?_⟩
      cases hb0 : L.inS .b <;> cases ha0 : R.inS .a <;> cases cb0 : L.col .b <;>
        cases ca0 : R.col .a <;>
        rw [hb0, ha0, cb0, ca0] at hbad <;>
        first
        | exact absurd (by decide) hbad
        | (rw [checkEndpointLB_def, checkEndpointLB_def]
           simp only [pairWinCol, pairWinKnown, hb0, ha0, cb0, ca0]
           decide)
    exact evalWin2Contra_contra hk hcut i hcol hkS .lb hlb
  have c_gf : (if L.inS .g != R.inS .f then
      (L.inS .g == L.col .g) && (R.inS .f == R.col .f) else true) = true := by
    by_contra hbad
    have hlb : checkWinLB (pairWinCol L R) (pairWinKnown useExt L R) = true := by
      rw [checkWinLB_def, List.any_eq_true]
      refine ⟨(.gf, 0, .blk .g false, .blk .f true), by decide, ?_⟩
      cases hg0 : L.inS .g <;> cases hf0 : R.inS .f <;> cases cg0 : L.col .g <;>
        cases cf0 : R.col .f <;>
        rw [hg0, hf0, cg0, cf0] at hbad <;>
        first
        | exact absurd (by decide) hbad
        | (rw [checkEndpointLB_def, checkEndpointLB_def]
           simp only [pairWinCol, pairWinKnown, hg0, hf0, cg0, cf0]
           decide)
    exact evalWin2Contra_contra hk hcut i hcol hkS .lb hlb
  dsimp only [pairCompat]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨c_an, c_fn⟩, c_bp⟩, c_gp⟩, c_ba⟩, c_gf⟩

theorem prePairCompat_of_adj {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {L R : BlockType} (hL : HasPreBlockType b S i L) (hR : HasPreBlockType b S (i + 1) R) :
    pairCompat false L R = true := by
  obtain ⟨_, hLs, hLe⟩ := (hasPreBlockType_def b S i L).mp hL
  obtain ⟨_, hRs, hRe⟩ := (hasPreBlockType_def b S (i + 1) R).mp hR
  exact pairCompat_aux hk hcut i false (winColors_pairWinCol hL hR)
    (winKnows_prePairWinKnown hcut hL hR)
    (hLe .an) (hLe .fn)
    (fun v hv ↦ by
      have h : ReducedVertex.block .b ((i + 1) - 1) ∈ S ↔ v = true := hRe .bp v hv
      rwa [add_sub_cancel_right] at h)
    (fun v hv ↦ by
      have h : ReducedVertex.block .g ((i + 1) - 1) ∈ S ↔ v = true := hRe .gp v hv
      rwa [add_sub_cancel_right] at h)
    (hRs .a) (hRs .f) (hLs .b) (hLs .g)

theorem pairCompat_of_adj {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {L R : BlockType} (hL : HasBlockType b S i L) (hR : HasBlockType b S (i + 1) R) :
    pairCompat true L R = true := by
  obtain ⟨_, hLs, hLe⟩ := (hasBlockType_def b S i L).mp hL
  obtain ⟨_, hRs, hRe⟩ := (hasBlockType_def b S (i + 1) R).mp hR
  exact pairCompat_aux hk hcut i true (winColors_pairWinCol hL.toPre hR.toPre)
    (winKnows_extPairWinKnown hcut hL hR)
    (hLe .an) (hLe .fn)
    (fun v hv ↦ by
      have h : ReducedVertex.block .b ((i + 1) - 1) ∈ S ↔ v = true := hRe .bp v hv
      rwa [add_sub_cancel_right] at h)
    (fun v hv ↦ by
      have h : ReducedVertex.block .g ((i + 1) - 1) ∈ S ↔ v = true := hRe .gp v hv
      rwa [add_sub_cancel_right] at h)
    (hRs .a) (hRs .f) (hLs .b) (hLs .g)

end WindowContras

/-! ### Step 1: Single-Block Classification (`exists_hasPreBlockType`) -/

section PreBlockTypes

private def win1Witnesses : List Win1Contra :=
  [ .lb,
    .isoU [(.d, false)],
    .isoU [(.c, false)],
    .isoS [(.c, false)],
    .isoU [(.b, false)],
    .isoU [(.g, false)],
    .isoS [(.g, false)],
    .splitExt .gp .lb (.addSwap [(.c, false), (.f, false)]),
    .splitExt .an .lb (.addSwap [(.b, false), (.c, false)]),
    .isoU [(.d, false), (.e, false)],
    .isoU [(.a, false), (.e, false)],
    .isoU [(.a, false)],
    .isoS [(.a, false)],
    .addSwap [(.c, false), (.d, false)],
    .isoS [(.b, false)],
    .isoU [(.c, false), (.f, false)],
    .addSwap [(.b, false), (.c, false)],
    .splitExt .an (.subSwapIsoS [(.a, false), (.b, false)] [(.c, false)]) .lb,
    .splitExt .fn .lb (.addSwap [(.f, false), (.g, false)]),
    .addSwap [(.c, false), (.f, false)],
    .subSwapLB [(.c, false), (.d, false)],
    .isoU [(.f, false)],
    .splitExt .bp .lb (.addSwap [(.a, false), (.b, false)]),
    .splitExt .gp (.subSwapIsoS [(.c, false), (.f, false)] [(.g, false)]) .lb,
    .subSwapIsoS [(.c, false), (.d, false)] [(.a, false), (.e, false)],
    .addSwap [(.d, false), (.e, false)] ]

private def basePreTypes : List BasicType :=
  [ .A1, .B1, .C1, .D1, .E1, .F1, .G1, .H1, .I1, .J1, .K1, .L1, .M1, .N1,
    .A2, .B2, .C2, .D2, .E2, .F2, .G2, .H2,
    .A3, .B3, .C3, .D3, .E3, .F3, .G3, .H3, .I3, .J3, .K3, .L3 ]

private def allSlots : List BlockSlot := [.a, .b, .c, .d, .e, .f, .g]

private def allExtSlots : List ExtSlot := [.bp, .gp, .an, .fn]

private def mkBoolMask (ba bb bc bd be bf bg : Bool) : BlockSlot → Bool
  | .a => ba | .b => bb | .c => bc | .d => bd | .e => be | .f => bf | .g => bg

private def mkWin1Known (inS : BlockSlot → Bool) (extra : Option (ExtSlot × Bool)) :
    WinEnd → Option Bool
  | .center => some true
  | .blk s false => some (inS s)
  | w => match extra with
    | some (e, v) => if w == extSlotToWinEnd e then some v else none
    | none => none

private def checkMask1 (c0 inS : BlockSlot → Bool) : Bool :=
  match basePreTypes.find? fun bt ↦
      allSlots.all (fun s ↦ (bt.col s == c0 s) && (bt.inS s == inS s)) with
  | none => win1Witnesses.any fun w ↦ evalWin1Contra w c0 (mkWin1Known inS none)
  | some bt =>
    allExtSlots.all fun e ↦
      match bt.preExtReq e with
      | none => true
      | some req =>
        win1Witnesses.any fun w ↦ evalWin1Contra w c0 (mkWin1Known inS (some (e, !req)))

private theorem checkConfig_c1 (ba bb bc bd be bf bg : Bool) :
    checkMask1 conf1 (mkBoolMask ba bb bc bd be bf bg) = true := by
  revert ba bb bc bd be bf bg; decide +kernel

private theorem checkConfig_c1f (ba bb bc bd be bf bg : Bool) :
    checkMask1 conf1.flip (mkBoolMask ba bb bc bd be bf bg) = true := by
  revert ba bb bc bd be bf bg; decide +kernel

private theorem checkConfig_c2 (ba bb bc bd be bf bg : Bool) :
    checkMask1 conf2 (mkBoolMask ba bb bc bd be bf bg) = true := by
  revert ba bb bc bd be bf bg; decide +kernel

private theorem checkConfig_c2f (ba bb bc bd be bf bg : Bool) :
    checkMask1 conf2.flip (mkBoolMask ba bb bc bd be bf bg) = true := by
  revert ba bb bc bd be bf bg; decide +kernel

private theorem checkConfig_c3 (ba bb bc bd be bf bg : Bool) :
    checkMask1 conf3 (mkBoolMask ba bb bc bd be bf bg) = true := by
  revert ba bb bc bd be bf bg; decide +kernel

private theorem checkConfig_c3f (ba bb bc bd be bf bg : Bool) :
    checkMask1 conf3.flip (mkBoolMask ba bb bc bd be bf bg) = true := by
  revert ba bb bc bd be bf bg; decide +kernel

private theorem exists_hasPreBlockType_of_check {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S)
    (i : ZMod (2 * k + 1)) {c0 : BlockSlot → Bool}
    (hcol : ∀ s, blockColoringOf b i s = c0 s)
    (hchk : ∀ inS : BlockSlot → Bool, checkMask1 c0 inS = true) :
    ∃ bt : BasicType, HasPreBlockType b S i ⟨bt, false⟩ := by
  classical
  have hcen : ReducedVertex.center ∈ S := ((isOptimalMaximalCut_def b S).mp hcut).2.2.2.2.1
  let inS : BlockSlot → Bool := fun s ↦ decide (ReducedVertex.block s i ∈ S)
  have hinS : ∀ s : BlockSlot, ReducedVertex.block s i ∈ S ↔ inS s = true := fun s ↦ by
    simp [inS]
  have hk_base : WinKnows (mkWin1Known inS none) S i := by
    rw [winKnows_def]
    intro w v hw
    cases w with
    | center =>
      simp only [mkWin1Known, Option.some.injEq] at hw
      rw [← hw]; exact ⟨fun _ ↦ rfl, fun _ ↦ hcen⟩
    | blk s r =>
      cases r <;> simp only [mkWin1Known] at hw
      · cases hw; exact hinS s
      · cases hw
    | bp | gp | an2 | fn2 => cases hw
  have hc := hchk inS
  dsimp only [checkMask1] at hc
  cases hfind : basePreTypes.find?
      (fun bt ↦ allSlots.all (fun s ↦ (bt.col s == c0 s) && (bt.inS s == inS s))) with
  | none =>
    rw [hfind] at hc
    obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hc
    exact absurd hw (evalWin1Contra_contra hk hcut i hcol hk_base w)
  | some bt =>
    rw [hfind] at hc
    have hpred := List.find?_some hfind
    simp only [allSlots, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      Bool.and_eq_true, beq_iff_eq] at hpred
    refine ⟨bt, (hasPreBlockType_def b S i ⟨bt, false⟩).mpr ⟨fun s ↦ ?_, fun s ↦ ?_,
      fun e v he ↦ ?_⟩⟩
    · have hs : bt.col s = c0 s := (hpred s (by cases s <;> simp)).1
      rw [hcol s]
      exact hs.symm
    · have hs : bt.inS s = inS s := (hpred s (by cases s <;> simp)).2
      rw [hinS s]
      exact hs ▸ Iff.rfl
    · have hce := List.all_eq_true.mp hc e (by cases e <;> decide)
      change (match bt.preExtReq e with | none => true | some req => _) = true at hce
      have he' : bt.preExtReq e = some v := he
      rw [he'] at hce
      by_contra hbad
      have hflip : e.toVertex i ∈ S ↔ (!v) = true := by
        cases v <;> simp_all
      have hk_extra : WinKnows (mkWin1Known inS (some (e, !v))) S i := by
        rw [winKnows_def]
        intro w z hw
        cases w with
        | center =>
          simp only [mkWin1Known, Option.some.injEq] at hw
          rw [← hw]; exact ⟨fun _ ↦ rfl, fun _ ↦ hcen⟩
        | blk s r =>
          cases r
          · simp only [mkWin1Known, Option.some.injEq] at hw; rw [← hw]; exact hinS s
          · dsimp only [mkWin1Known] at hw
            split_ifs at hw with hwe
            cases hw; rw [beq_iff_eq.mp hwe, extSlotToWinEnd_toVertex]; exact hflip
        | bp | gp | an2 | fn2 =>
          dsimp only [mkWin1Known] at hw
          split_ifs at hw with hwe
          cases hw; rw [beq_iff_eq.mp hwe, extSlotToWinEnd_toVertex]; exact hflip
      obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hce
      exact evalWin1Contra_contra hk hcut i hcol hk_extra w hw

private theorem exists_hasPreBlockType_six {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S)
    (i : ZMod (2 * k + 1)) {c0 : BlockSlot → Bool}
    (hmem : c0 ∈ ([conf1, conf1.flip, conf2, conf2.flip, conf3, conf3.flip] : List BlockColoring))
    (hcol : ∀ s, blockColoringOf b i s = c0 s) :
    ∃ bt : BasicType, HasPreBlockType b S i ⟨bt, false⟩ := by
  have mk_ok : ∀ (P : (BlockSlot → Bool) → Prop),
      (∀ ba bb bc bd be bf bg : Bool, P (mkBoolMask ba bb bc bd be bf bg)) →
      ∀ f : BlockSlot → Bool, P f := fun P h f ↦ by
    have heq : mkBoolMask (f .a) (f .b) (f .c) (f .d) (f .e) (f .f) (f .g) = f := by
      funext s; cases s <;> rfl
    rw [← heq]
    exact h (f .a) (f .b) (f .c) (f .d) (f .e) (f .f) (f .g)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_hasPreBlockType_of_check hk hcut i hcol (mk_ok _ checkConfig_c1)
  · exact exists_hasPreBlockType_of_check hk hcut i hcol (mk_ok _ checkConfig_c1f)
  · exact exists_hasPreBlockType_of_check hk hcut i hcol (mk_ok _ checkConfig_c2)
  · exact exists_hasPreBlockType_of_check hk hcut i hcol (mk_ok _ checkConfig_c2f)
  · exact exists_hasPreBlockType_of_check hk hcut i hcol (mk_ok _ checkConfig_c3)
  · exact exists_hasPreBlockType_of_check hk hcut i hcol (mk_ok _ checkConfig_c3f)

private theorem blockColoringOf_twist' {k : ℕ} (b : ReducedVertex k → ℤ)
    (i : ZMod (2 * k + 1)) (s : BlockSlot) :
    blockColoringOf (fun v ↦ b v.twist) (-i) s = blockColoringOf b i s.twist := by
  change decide (b (ReducedVertex.block s (-i)).twist = 1) = decide (b (.block s.twist i) = 1)
  rw [ReducedVertex.twist_block, neg_neg]

private theorem exists_hasPreBlockType_eight {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S)
    (i : ZMod (2 * k + 1)) {c0 : BlockSlot → Bool}
    (hmem : c0 ∈ ([conf1, conf1.flip, conf2, conf2.flip, conf3, conf3.flip,
      conf2.twist, conf2.twist.flip] : List BlockColoring))
    (hcol : ∀ s, blockColoringOf b i s = c0 s) :
    ∃ bt : BasicType, HasPreBlockType b S i ⟨bt, false⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_hasPreBlockType_six hk hcut i (by simp) hcol
  · exact exists_hasPreBlockType_six hk hcut i (by simp) hcol
  · exact exists_hasPreBlockType_six hk hcut i (by simp) hcol
  · exact exists_hasPreBlockType_six hk hcut i (by simp) hcol
  · exact exists_hasPreBlockType_six hk hcut i (by simp) hcol
  · exact exists_hasPreBlockType_six hk hcut i (by simp) hcol
  · have hcol' : ∀ s, blockColoringOf (fun v ↦ b v.twist) (-i) s = conf2 s := fun s ↦ by
      rw [blockColoringOf_twist', hcol s.twist]; cases s <;> rfl
    obtain ⟨bt, hbt⟩ := exists_hasPreBlockType_six hk (optimalCut_twist hcut) (-i) (by simp) hcol'
    have hbt1 := ((hasPreBlockType_def _ _ (-i) ⟨bt, false⟩).mp hbt).1
    have hbt_eq : ∀ s : BlockSlot, conf2 s = bt.col s := fun s ↦
      (hcol' s).symm.trans (hbt1 s)
    have h2 : bt ∈ ([.A2, .B2, .C2, .D2, .E2, .F2, .G2, .H2] : List BasicType) := by
      rcases basicType_isConf2_of_col_eq (s := conf2) hbt_eq with h | h
      · exact h
      · exact absurd (.inl fun _ ↦ rfl) h
    exact ⟨bt.twist, hasPreBlockType_twist_of_conf2 b S i bt h2 hbt⟩
  · have hcol' : ∀ s, blockColoringOf (fun v ↦ b v.twist) (-i) s = conf2.flip s := fun s ↦ by
      rw [blockColoringOf_twist', hcol s.twist]; cases s <;> rfl
    obtain ⟨bt, hbt⟩ := exists_hasPreBlockType_six hk (optimalCut_twist hcut) (-i) (by simp) hcol'
    have hbt1 := ((hasPreBlockType_def _ _ (-i) ⟨bt, false⟩).mp hbt).1
    have hbt_eq : ∀ s : BlockSlot, conf2.flip s = bt.col s := fun s ↦
      (hcol' s).symm.trans (hbt1 s)
    have h2 : bt ∈ ([.A2, .B2, .C2, .D2, .E2, .F2, .G2, .H2] : List BasicType) := by
      rcases basicType_isConf2_of_col_eq (s := conf2.flip) hbt_eq with h | h
      · exact h
      · exact absurd (.inr fun _ ↦ rfl) h
    exact ⟨bt.twist, hasPreBlockType_twist_of_conf2 b S i bt h2 hbt⟩

/-- Every block `i` has a pre-`H_2` block type from the 84-type list. -/
theorem exists_hasPreBlockType {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1)) :
    ∃ t : BlockType, HasPreBlockType b S i t := by
  obtain ⟨hb, hval0, _⟩ := (isOptimalMaximalCut_def b S).mp hcut
  have hval : (reducedGoldbergGraph k).valuationFlowNumber b < 9 / 2 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hinv : 1 / ((k : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  obtain ⟨c0, hc0, heq | hrev⟩ := blockColoring_matches_eight_up_to_rev hb hval i
  · have hc0' : c0 ∈ ([conf1, conf1.flip, conf2, conf2.flip, conf3, conf3.flip,
        conf2.twist, conf2.twist.flip] : List BlockColoring) := by
      simpa [List.mem_cons] using hc0
    obtain ⟨bt, hbt⟩ := exists_hasPreBlockType_eight hk hcut i hc0' (fun s ↦ congrFun heq s)
    exact ⟨⟨bt, false⟩, hbt⟩
  · have hc0' : c0 ∈ ([conf1, conf1.flip, conf2, conf2.flip, conf3, conf3.flip,
        conf2.twist, conf2.twist.flip] : List BlockColoring) := by
      simpa [List.mem_cons] using hc0
    have hcol' : ∀ s, blockColoringOf (fun v ↦ b v.rev) (-i) s = c0 s := fun s ↦ by
      have hr : blockColoringOf (fun v ↦ b v.rev) (-i) s = blockColoringOf b i s.rev := by
        change decide (b (ReducedVertex.block s (-i)).rev = 1) = decide (b (.block s.rev i) = 1)
        rw [ReducedVertex.rev_block, neg_neg]
      rw [hr, hrev]
      exact congrArg c0 (BlockSlot.rev_rev s)
    obtain ⟨bt, hbt⟩ := exists_hasPreBlockType_eight hk (optimalCut_rev hcut) (-i) hc0' hcol'
    exact ⟨⟨bt, true⟩, (hasPreBlockType_rev_iff b S i ⟨bt, false⟩).mpr hbt⟩

end PreBlockTypes

/-! ### Step 2: `H_2` External Constraints (`Claim 10`) and `Claim 11` (`no D_3 / D_3^T`) -/

section ClaimL260AndL363

private def h2AnWitness (R : BlockType) : Option Win2Contra :=
  match R with
  | ⟨.B1, true⟩ | ⟨.D1, true⟩ | ⟨.G1, false⟩ | ⟨.E2, false⟩ | ⟨.B4, true⟩ =>
      some (.path3 (.f, false) (.g, false) (.f, true))
  | ⟨.A3, true⟩ | ⟨.B3, true⟩ | ⟨.C3, true⟩ =>
      some (.tree7 [(.f, false), (.g, false), (.b, true), (.c, true),
        (.e, true), (.f, true), (.g, true)])
  | ⟨.A2, true⟩ | ⟨.B2, true⟩ | ⟨.A4, false⟩ | ⟨.B4, false⟩
  | ⟨.H3, false⟩ | ⟨.I3, false⟩ | ⟨.J3, false⟩ | ⟨.K3, false⟩ =>
      some (.splitOuter .bp .lb
        (.addSwap [(.a, false), (.b, false), (.c, false), (.d, false), (.e, false), (.g, false)]))
  | _ => none

private def h2FnWitness (R : BlockType) : Option Win2Contra :=
  match R with
  | ⟨.B2, false⟩ => some (.path3 (.b, false) (.a, true) (.e, true))
  | ⟨.E4, true⟩ => some (.path3 (.b, false) (.a, true) (.b, true))
  | ⟨.A3, true⟩ | ⟨.B3, true⟩ | ⟨.C3, true⟩ =>
      some (.tree7 [(.f, false), (.g, false), (.b, true), (.c, true),
        (.e, true), (.f, true), (.g, true)])
  | ⟨.C1, false⟩ | ⟨.D1, false⟩ | ⟨.H1, true⟩ =>
      some (.splitOuter .bp .lb
        (.addSwap [(.a, false), (.b, false), (.c, false), (.d, false), (.e, false), (.a, true)]))
  | ⟨.A2, true⟩ | ⟨.B2, true⟩ | ⟨.A4, false⟩ | ⟨.B4, false⟩
  | ⟨.H3, false⟩ | ⟨.I3, false⟩ | ⟨.J3, false⟩ | ⟨.K3, false⟩ =>
      some (.splitOuter .bp .lb
        (.addSwap [(.a, false), (.b, false), (.c, false), (.d, false), (.e, false), (.g, false)]))
  | _ => none

private def h2GpWitness (L : BlockType) : Option Win2Contra :=
  match L with
  | ⟨.C1, true⟩ | ⟨.D1, true⟩ | ⟨.H1, false⟩ =>
      some (.addSwap [(.b, false), (.a, true)])
  | ⟨.B2, true⟩ =>
      some (.addSwap [(.b, false), (.c, false), (.a, true), (.e, true)])
  | _ => none

private def e4LLWitness (LL : BlockType) : Option Win2Contra :=
  match LL with
  | ⟨.C1, true⟩ | ⟨.D1, true⟩ | ⟨.H1, false⟩ | ⟨.J1, false⟩ | ⟨.K1, false⟩
  | ⟨.M1, false⟩ | ⟨.B2, true⟩ | ⟨.F2, false⟩ | ⟨.B3, true⟩ | ⟨.J3, false⟩ =>
      some (.path3 (.b, false) (.a, true) (.b, true))
  | ⟨.E4, false⟩ | ⟨.E4, true⟩ | ⟨.G4, false⟩ =>
      some (.path3 (.a, false) (.b, false) (.a, true))
  | ⟨.F3, false⟩ =>
      some (.tree7 [(.a, false), (.b, false), (.c, false), (.e, false),
        (.f, false), (.a, true), (.b, true)])
  | ⟨.J1, true⟩ => some (.subSwapLB [(.e, false), (.g, false)])
  | _ => none

private theorem h2An_check :
    allBlockTypes.all (fun R ↦
      if pairCompat false ⟨.H2, false⟩ R && R.inS .a then
        match h2AnWitness R with
        | some w => evalWin2Contra w (pairWinCol ⟨.H2, false⟩ R) (pairWinKnown false ⟨.H2, false⟩ R)
        | none => false
      else true) = true := by
  decide +kernel

private theorem h2Fn_check :
    allBlockTypes.all (fun R ↦
      if pairCompat false ⟨.H2, false⟩ R && R.inS .f then
        match h2FnWitness R with
        | some w => evalWin2Contra w (pairWinCol ⟨.H2, false⟩ R) (pairWinKnown false ⟨.H2, false⟩ R)
        | none => false
      else true) = true := by
  decide +kernel

private theorem h2Gp_check :
    allBlockTypes.all (fun L ↦
      if pairCompat false L ⟨.H2, false⟩ && L.inS .g && (L != ⟨.E4, false⟩) then
        match h2GpWitness L with
        | some w => evalWin2Contra w (pairWinCol L ⟨.H2, false⟩) (pairWinKnown false L ⟨.H2, false⟩)
        | none => false
      else true) = true := by
  decide +kernel

private theorem h2Gp_E4_bpT_check :
    evalWin2Contra (.addSwap [(.a, false), (.b, false), (.a, true), (.e, true)])
      (pairWinCol ⟨.E4, false⟩ ⟨.H2, false⟩)
      (fun w ↦ if w == .bp then some true else pairWinKnown false ⟨.E4, false⟩ ⟨.H2, false⟩ w) =
      true := by
  decide +kernel

private theorem e4LL_check :
    allBlockTypes.all (fun LL ↦
      if pairCompat false LL ⟨.E4, false⟩ && (!LL.inS .b) && LL.inS .g then
        match e4LLWitness LL with
        | some w =>
          evalWin2Contra w (pairWinCol LL ⟨.E4, false⟩) (pairWinKnown false LL ⟨.E4, false⟩)
        | none => false
      else true) = true := by
  decide +kernel

private theorem hasBlockType_H2_of_hasPreBlockType {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S)
    {i : ZMod (2 * k + 1)} (hH2 : HasPreBlockType b S i ⟨.H2, false⟩) :
    HasBlockType b S i ⟨.H2, false⟩ := by
  have han : ReducedVertex.block .a (i + 1) ∉ S := by
    intro ha
    obtain ⟨R, hR⟩ := exists_hasPreBlockType hk hcut (i + 1)
    have hcomp := prePairCompat_of_adj hk hcut i hH2 hR
    have hRa : R.inS .a = true := (((hasPreBlockType_def b S (i + 1) R).mp hR).2.1 .a).mp ha
    have hc := List.all_eq_true.mp h2An_check R (mem_allBlockTypes R)
    simp only [hcomp, hRa, Bool.and_true, ↓reduceIte] at hc
    cases hw : h2AnWitness R with
    | none => simp [hw] at hc
    | some w =>
      rw [hw] at hc
      exact evalWin2Contra_contra hk hcut i (winColors_pairWinCol hH2 hR)
        (winKnows_prePairWinKnown hcut hH2 hR) w hc
  have hfn : ReducedVertex.block .f (i + 1) ∉ S := by
    intro hf
    obtain ⟨R, hR⟩ := exists_hasPreBlockType hk hcut (i + 1)
    have hcomp := prePairCompat_of_adj hk hcut i hH2 hR
    have hRf : R.inS .f = true := (((hasPreBlockType_def b S (i + 1) R).mp hR).2.1 .f).mp hf
    have hc := List.all_eq_true.mp h2Fn_check R (mem_allBlockTypes R)
    simp only [hcomp, hRf, Bool.and_true, ↓reduceIte] at hc
    cases hw : h2FnWitness R with
    | none => simp [hw] at hc
    | some w =>
      rw [hw] at hc
      exact evalWin2Contra_contra hk hcut i (winColors_pairWinCol hH2 hR)
        (winKnows_prePairWinKnown hcut hH2 hR) w hc
  have hgp : ReducedVertex.block .g (i - 1) ∉ S := by
    intro hg
    obtain ⟨L, hL⟩ := exists_hasPreBlockType hk hcut (i - 1)
    have hL' : HasPreBlockType b S ((i - 1) + 1) ⟨.H2, false⟩ := by
      simpa [sub_add_cancel] using hH2
    have hcomp := prePairCompat_of_adj hk hcut (i - 1) hL hL'
    have hLg : L.inS .g = true := (((hasPreBlockType_def b S (i - 1) L).mp hL).2.1 .g).mp hg
    by_cases hE4 : L = ⟨.E4, false⟩
    · subst hE4
      by_cases hbp : ReducedVertex.block .b (i - 2) ∈ S
      · have hbp' : (WinEnd.bp).toVertex (i - 1) ∈ S := by
          change ReducedVertex.block .b ((i - 1) - 1) ∈ S
          simpa only [sub_sub, one_add_one_eq_two] using hbp
        have hkS' := winKnows_updWinEnd (winKnows_prePairWinKnown hcut hL hL') .bp true
          ⟨fun _ ↦ rfl, fun _ ↦ hbp'⟩
        exact evalWin2Contra_contra hk hcut (i - 1) (winColors_pairWinCol hL hL') hkS'
          (.addSwap [(.a, false), (.b, false), (.a, true), (.e, true)]) h2Gp_E4_bpT_check
      · obtain ⟨LL, hLL⟩ := exists_hasPreBlockType hk hcut (i - 2)
        have hL'' : HasPreBlockType b S ((i - 2) + 1) ⟨.E4, false⟩ := by
          have hid : (i - 2 : ZMod (2 * k + 1)) + 1 = i - 1 := by ring
          simpa [hid] using hL
        have hcomp2 := prePairCompat_of_adj hk hcut (i - 2) hLL hL''
        obtain ⟨_, hLLs, _⟩ := (hasPreBlockType_def b S (i - 2) LL).mp hLL
        have hLLb : (!LL.inS .b) = true := by
          cases hb' : LL.inS .b
          · rfl
          · exact absurd ((hLLs .b).mpr hb') hbp
        have hLLg : LL.inS .g = true := (hLLs .g).mp (by
          have hreq : (⟨.E4, false⟩ : BlockType).preExtReq .gp = some true := rfl
          have he : ReducedVertex.block .g ((i - 1) - 1) ∈ S ↔ true = true :=
            (((hasPreBlockType_def b S (i - 1) ⟨.E4, false⟩).mp hL).2.2 .gp true hreq)
          have hid : (i - 1 : ZMod (2 * k + 1)) - 1 = i - 2 := by ring
          exact (hid ▸ he).mpr rfl)
        have hc := List.all_eq_true.mp e4LL_check LL (mem_allBlockTypes LL)
        simp only [hcomp2, hLLb, hLLg, Bool.true_and, ↓reduceIte] at hc
        cases hw : e4LLWitness LL with
        | none => simp [hw] at hc
        | some w =>
          rw [hw] at hc
          exact evalWin2Contra_contra hk hcut (i - 2) (winColors_pairWinCol hLL hL'')
            (winKnows_prePairWinKnown hcut hLL hL'') w hc
    · have hne : (L != ⟨.E4, false⟩) = true := bne_iff_ne.mpr hE4
      have hc := List.all_eq_true.mp h2Gp_check L (mem_allBlockTypes L)
      simp only [hcomp, hLg, hne, Bool.true_and, ↓reduceIte] at hc
      cases hw : h2GpWitness L with
      | none => simp [hw] at hc
      | some w =>
        rw [hw] at hc
        exact evalWin2Contra_contra hk hcut (i - 1) (winColors_pairWinCol hL hL')
          (winKnows_prePairWinKnown hcut hL hL') w hc
  obtain ⟨hH2_1, hH2_2, _⟩ := (hasPreBlockType_def b S i ⟨.H2, false⟩).mp hH2
  refine (hasBlockType_def b S i ⟨.H2, false⟩).mpr ⟨hH2_1, hH2_2, fun e v he ↦ ?_⟩
  cases e <;> cases he
  · exact ⟨fun h ↦ absurd h hgp, fun h ↦ absurd h Bool.false_ne_true⟩
  · exact ⟨fun h ↦ absurd h han, fun h ↦ absurd h Bool.false_ne_true⟩
  · exact ⟨fun h ↦ absurd h hfn, fun h ↦ absurd h Bool.false_ne_true⟩

private theorem hasPreBlockType_H4_to_H2_twist {k : ℕ} {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} {i : ZMod (2 * k + 1)} (hH4 : HasPreBlockType b S i ⟨.H4, false⟩) :
    HasPreBlockType (fun v ↦ b v.twist) (ReducedVertex.twist ⁻¹' S) (-i) ⟨.H2, false⟩ := by
  obtain ⟨hc, hs, _⟩ := (hasPreBlockType_def b S i ⟨.H4, false⟩).mp hH4
  refine (hasPreBlockType_def _ _ (-i) ⟨.H2, false⟩).mpr ⟨fun s ↦ ?_, fun s ↦ ?_, fun e v he ↦ ?_⟩
  · rw [blockColoringOf_twist', hc s.twist]; cases s <;> rfl
  · simp only [Set.mem_preimage, ReducedVertex.twist_block, neg_neg]
    rw [hs s.twist]; cases s <;> rfl
  · cases e <;> cases he

/-- **`Claim 10` (`goldberg.tex:260-262`, `Figures 3--5`)**: every block `i`
of `H_{2k+1}` realizes one of the 84 block types (including all external constraints of
`H_2`/`H_4`). -/
theorem exists_hasBlockType {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1)) :
    ∃ t : BlockType, HasBlockType b S i t := by
  obtain ⟨⟨bt, r⟩, hpre⟩ := exists_hasPreBlockType hk hcut i
  cases r with
  | false =>
    cases bt with
    | H2 => exact ⟨⟨.H2, false⟩, hasBlockType_H2_of_hasPreBlockType hk hcut hpre⟩
    | H4 =>
      have h2 := hasBlockType_H2_of_hasPreBlockType hk (optimalCut_twist hcut)
        (hasPreBlockType_H4_to_H2_twist hpre)
      exact ⟨⟨.H4, false⟩, hasBlockType_twist_of_conf2 b S i .H2 (by decide) h2⟩
    | _ =>
      obtain ⟨h1, h2, h3⟩ := (hasPreBlockType_def b S i _).mp hpre
      refine ⟨⟨_, false⟩, (hasBlockType_def b S i _).mpr ⟨h1, h2, fun e v he ↦ h3 e v ?_⟩⟩
      cases e <;> exact he
  | true =>
    have hpre' : HasPreBlockType (fun v ↦ b v.rev) (ReducedVertex.rev ⁻¹' S) (-i) ⟨bt, false⟩ :=
      (hasPreBlockType_rev_iff b S i ⟨bt, false⟩).mp hpre
    cases bt with
    | H2 =>
      have hbt' := hasBlockType_H2_of_hasPreBlockType hk (optimalCut_rev hcut) hpre'
      exact ⟨⟨.H2, true⟩, (hasBlockType_rev_iff b S i ⟨.H2, false⟩).mpr hbt'⟩
    | H4 =>
      have h2 := hasBlockType_H2_of_hasPreBlockType hk (optimalCut_twist (optimalCut_rev hcut))
        (hasPreBlockType_H4_to_H2_twist hpre')
      have h4 := hasBlockType_twist_of_conf2 (fun v ↦ b v.rev) (ReducedVertex.rev ⁻¹' S) (-i)
        .H2 (by decide) h2
      exact ⟨⟨.H4, true⟩, (hasBlockType_rev_iff b S i ⟨.H4, false⟩).mpr h4⟩
    | _ =>
      obtain ⟨h1, h2, h3⟩ := (hasPreBlockType_def b S i _).mp hpre
      refine ⟨⟨_, true⟩, (hasBlockType_def b S i _).mpr ⟨h1, h2, fun e v he ↦ h3 e v ?_⟩⟩
      cases e <;> exact he

private def d3Witness (L : BlockType) : Option Win2Contra :=
  match L with
  | ⟨.E1, false⟩ | ⟨.M1, true⟩ | ⟨.N1, true⟩ =>
      some (.path3 (.g, false) (.f, true) (.c, true))
  | ⟨.E1, true⟩ | ⟨.L1, false⟩ | ⟨.N1, false⟩ | ⟨.C2, true⟩ | ⟨.G2, false⟩ | ⟨.H2, false⟩
  | ⟨.D3, true⟩ | ⟨.E3, true⟩ | ⟨.F3, true⟩ | ⟨.G3, true⟩ | ⟨.K3, false⟩ | ⟨.L3, false⟩ =>
      some (.path3 (.b, false) (.a, true) (.e, true))
  | ⟨.H2, true⟩ => some (.path3 (.f, false) (.g, false) (.f, true))
  | ⟨.C4, false⟩ => some (.path3 (.e, false) (.g, false) (.f, true))
  | ⟨.G4, true⟩ | ⟨.H4, false⟩ | ⟨.H4, true⟩ =>
      some (.path3 (.a, false) (.b, false) (.a, true))
  | ⟨.G3, false⟩ =>
      some (.tree7 [(.a, false), (.b, false), (.c, false), (.e, false),
        (.f, false), (.a, true), (.e, true)])
  | ⟨.C2, false⟩ => some (.addSwap [(.f, false), (.g, false), (.c, true), (.f, true)])
  | ⟨.C4, true⟩ => some (.addSwap [(.a, false), (.b, false), (.a, true), (.e, true)])
  | ⟨.L3, true⟩ => some (.addSwap [(.b, false), (.c, false), (.a, true), (.e, true)])
  | _ => none

private theorem d3_check :
    allBlockTypes.all (fun L ↦
      if pairCompat true L ⟨.D3, false⟩ then
        match d3Witness L with
        | some w => evalWin2Contra w (pairWinCol L ⟨.D3, false⟩) (pairWinKnown true L ⟨.D3, false⟩)
        | none => false
      else true) = true := by
  decide +kernel

/-- **`Claim 11` (`goldberg.tex:363-370`, `D_3` case)**: no block has type `D_3`. -/
theorem not_hasBlockType_D3 {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1)) :
    ¬ HasBlockType b S i ⟨.D3, false⟩ := by
  intro hD3
  obtain ⟨L, hL⟩ := exists_hasBlockType hk hcut (i - 1)
  have hD3' : HasBlockType b S ((i - 1) + 1) ⟨.D3, false⟩ := by simpa [sub_add_cancel] using hD3
  have hcomp := pairCompat_of_adj hk hcut (i - 1) hL hD3'
  have hc := List.all_eq_true.mp d3_check L (mem_allBlockTypes L)
  simp only [hcomp, ↓reduceIte] at hc
  cases hw : d3Witness L with
  | none => simp [hw] at hc
  | some w =>
    rw [hw] at hc
    exact evalWin2Contra_contra hk hcut (i - 1) (winColors_pairWinCol hL.toPre hD3'.toPre)
      (winKnows_extPairWinKnown hcut hL hD3') w hc

/-- **`Claim 11` (`goldberg.tex:363-370`, `D_3^T` case)**: no block has type `D_3^T`. -/
theorem not_hasBlockType_D3_rev {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1)) :
    ¬ HasBlockType b S i ⟨.D3, true⟩ := by
  intro hD3T
  exact not_hasBlockType_D3 hk (optimalCut_rev hcut) (-i)
    ((hasBlockType_rev_iff b S i ⟨.D3, false⟩).mp hD3T)

/-- Combined **`Claim 10` + `Claim 11`**: every block `i` has a surviving block type (`≠ D_3,
D_3^T`). -/
theorem exists_survivingBlockType {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1)) :
    ∃ t : BlockType, t.basic ≠ .D3 ∧ HasBlockType b S i t := by
  obtain ⟨t, ht⟩ := exists_hasBlockType hk hcut i
  by_cases hD3 : t.basic = .D3
  · rcases t with ⟨bt, _ | _⟩
    · dsimp only at hD3; subst hD3; exact absurd ht (not_hasBlockType_D3 hk hcut i)
    · dsimp only at hD3; subst hD3; exact absurd ht (not_hasBlockType_D3_rev hk hcut i)
  · exact ⟨t, hD3, ht⟩

end ClaimL260AndL363

end Papers.arxiv_2109_02921
