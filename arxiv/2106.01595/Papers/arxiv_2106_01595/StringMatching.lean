module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akio Nishimoto, Noriki Fujisato, Yuto
   Nakashima, Shunsuke Inenaga, "Position Heaps for Cartesian-tree Matching on Strings and
   Tries", arXiv:2106.01595, https://arxiv.org/abs/2106.01595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01595.Factorization

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# String Pattern Matching with Cartesian-Tree Position Heaps (Theorem 4)

Formalizes Theorem 4 (`main.tex:1181-1188`) of Nishimoto–Fujisato–Nakashima–Inenaga
(`arXiv:2106.01595`): using the `O(n)`-space edge-sorted `CPH(S)` augmented with maximal reach
pointers (`StringCPHIndex` from `StringIndex.lean`), `matchString idx P` finds all `occ`
Cartesian-tree occurrences of `P` in `S` in `O(m(σ_P + log(min{m, h})) + occ)` elementary steps.
-/

namespace Papers.arxiv_2106_01595

public section

section StringPatternMatching

variable {α : Type*} [LinearOrder α]

/-- Output of `matchString`. -/
structure StringMatchResult where
  /-- All `0`-based text positions `i` where `S[i..i+m-1] ≈ P` (duplicate-free). -/
  occurrences : List ℕ
  /-- Total elementary steps charged during matching. -/
  steps : ℕ

/-- Verify all `k` blocks' CPH descendant conditions for candidate starting position `i`,
returning `(ok, steps)`. -/
def checkAllBlocksDesc (idx : StringCPHIndex) (i : ℕ) : List FactorBlock → Bool × ℕ
  | [] => (true, 1)
  | b :: rest =>
    let v := idx.strLen - (i + b.offset)
    let mv := idx.mrp.getD v 0
    let okB := decide (idx.tin.getD b.nodeId 0 ≤ idx.tin.getD mv 0 ∧
      idx.tin.getD mv 0 < idx.tout.getD b.nodeId 0)
    if okB then
      let (okR, stR) := checkAllBlocksDesc idx i rest
      (okR, stR + 1)
    else (false, 1)

private theorem checkAllBlocksDesc_spec (idx : StringCPHIndex) (i : ℕ) :
    ∀ bs : List FactorBlock,
      let res := checkAllBlocksDesc idx i bs
      (res.1 = true ↔ ∀ b ∈ bs,
        idx.tin.getD b.nodeId 0 ≤ idx.tin.getD (idx.mrp.getD (idx.strLen - (i + b.offset)) 0) 0 ∧
        idx.tin.getD (idx.mrp.getD (idx.strLen - (i + b.offset)) 0) 0 < idx.tout.getD b.nodeId 0) ∧
      res.2 ≤ bs.length + 1
  | [] => ⟨by simp [checkAllBlocksDesc], by simp [checkAllBlocksDesc]⟩
  | b :: rest => by
    have ih := checkAllBlocksDesc_spec idx i rest
    dsimp only [checkAllBlocksDesc]
    by_cases hok : idx.tin.getD b.nodeId 0 ≤
        idx.tin.getD (idx.mrp.getD (idx.strLen - (i + b.offset)) 0) 0 ∧
        idx.tin.getD (idx.mrp.getD (idx.strLen - (i + b.offset)) 0) 0 < idx.tout.getD b.nodeId 0
    · simp only [decide_eq_true hok, ↓reduceIte]
      rcases hr : checkAllBlocksDesc idx i rest with ⟨okR, stR⟩
      rw [hr] at ih
      dsimp only at ih ⊢
      refine ⟨?_, by simp only [List.length_cons]; omega⟩
      rw [ih.1]
      constructor
      · intro h b' hb'
        rw [List.mem_cons] at hb'
        rcases hb' with rfl | hbr
        · exact hok
        · exact h b' hbr
      · intro h b' hbr; exact h b' (List.mem_cons_of_mem b hbr)
    · simp only [decide_eq_false hok, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨fun h => absurd h (by simp), fun h => absurd (h b List.mem_cons_self) hok⟩,
        by simp⟩

/-- Verify one block's zero positions `zs` for candidate starting position `i` using `idx.pdS`,
returning `(ok, steps)`. -/
def checkBlockZeros (pdS pdP : List ℕ) (i offset : ℕ) : List ℕ → Bool × ℕ
  | [] => (true, 1)
  | z :: rest =>
    let k := offset + z
    let raw := pdS.getD (i + k) 0
    let textVal := if raw ≤ k then raw else 0
    if textVal = pdP.getD k 0 then
      let (okR, stR) := checkBlockZeros pdS pdP i offset rest
      (okR, stR + 1)
    else (false, 1)

private theorem checkBlockZeros_spec (pdS pdP : List ℕ) (i offset : ℕ) :
    ∀ zs : List ℕ,
      let res := checkBlockZeros pdS pdP i offset zs
      (res.1 = true ↔ ∀ z ∈ zs,
        (if pdS.getD (i + (offset + z)) 0 ≤ offset + z then
          pdS.getD (i + (offset + z)) 0 else 0) = pdP.getD (offset + z) 0) ∧
      res.2 ≤ zs.length + 1
  | [] => ⟨by simp [checkBlockZeros], by simp [checkBlockZeros]⟩
  | z :: rest => by
    have ih := checkBlockZeros_spec pdS pdP i offset rest
    dsimp only [checkBlockZeros]
    by_cases heq : (if pdS.getD (i + (offset + z)) 0 ≤ offset + z then
        pdS.getD (i + (offset + z)) 0 else 0) = pdP.getD (offset + z) 0
    · simp only [heq, ↓reduceIte]
      rcases hr : checkBlockZeros pdS pdP i offset rest with ⟨okR, stR⟩
      rw [hr] at ih
      dsimp only at ih ⊢
      refine ⟨?_, by simp only [List.length_cons]; omega⟩
      rw [ih.1]
      constructor
      · intro h z' hz'; rw [List.mem_cons] at hz'
        rcases hz' with rfl | hzr
        · exact heq
        · exact h z' hzr
      · intro h z' hzr; exact h z' (List.mem_cons_of_mem z hzr)
    · simp only [heq, ↓reduceIte]
      exact ⟨⟨fun h => absurd h (by simp), fun h => absurd (h z List.mem_cons_self) heq⟩,
        by simp⟩

/-- Verify all tail blocks' zero positions for candidate starting position `i`. -/
def checkAllBlockZeros (pdS pdP : List ℕ) (i : ℕ) : List (FactorBlock × List ℕ) → Bool × ℕ
  | [] => (true, 1)
  | (b, zs) :: rest =>
    let (okB, stB) := checkBlockZeros pdS pdP i b.offset zs
    if okB then
      let (okR, stR) := checkAllBlockZeros pdS pdP i rest
      (okR, stB + stR)
    else (false, stB)

private theorem checkAllBlockZeros_spec (pdS pdP : List ℕ) (i : ℕ) (bound : ℕ) :
    ∀ bzs : List (FactorBlock × List ℕ),
      (∀ p ∈ bzs, p.2.length ≤ bound) →
      let res := checkAllBlockZeros pdS pdP i bzs
      (res.1 = true ↔ ∀ p ∈ bzs, ∀ z ∈ p.2,
        (if pdS.getD (i + (p.1.offset + z)) 0 ≤ p.1.offset + z then
          pdS.getD (i + (p.1.offset + z)) 0 else 0) = pdP.getD (p.1.offset + z) 0) ∧
      res.2 ≤ bzs.length * (bound + 1) + 1
  | [], _ => ⟨by simp [checkAllBlockZeros], by simp [checkAllBlockZeros]⟩
  | (b, zs) :: rest, hb => by
    have hzb : zs.length ≤ bound := hb (b, zs) List.mem_cons_self
    have hcb := checkBlockZeros_spec pdS pdP i b.offset zs
    rcases h1 : checkBlockZeros pdS pdP i b.offset zs with ⟨okB, stB⟩
    rw [h1] at hcb
    dsimp only at hcb
    have ih := checkAllBlockZeros_spec pdS pdP i bound rest
      (fun p hp => hb p (List.mem_cons_of_mem _ hp))
    dsimp only [checkAllBlockZeros]
    rw [h1]
    dsimp only
    cases okB with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨fun h => absurd h (by simp), fun h => ?_⟩, ?_⟩
      · have := hcb.1.mpr (h (b, zs) List.mem_cons_self)
        exact absurd this (by simp)
      · rw [List.length_cons, Nat.succ_mul]; omega
    | true =>
      simp only [↓reduceIte]
      rcases h2 : checkAllBlockZeros pdS pdP i rest with ⟨okR, stR⟩
      rw [h2] at ih
      dsimp only at ih ⊢
      refine ⟨?_, ?_⟩
      · rw [ih.1]
        constructor
        · intro h p hp
          rw [List.mem_cons] at hp
          rcases hp with rfl | hpr
          · exact hcb.1.mp rfl
          · exact h p hpr
        · intro h p hpr; exact h p (List.mem_cons_of_mem _ hpr)
      · rw [List.length_cons, Nat.succ_mul]; omega

/-- Filter a list of candidate starting positions `cands` using `checkAllBlocksDesc` and
`checkAllBlockZeros`, returning `(matched, totalSteps)`. -/
def filterCandidates (idx : StringCPHIndex) (pdP : List ℕ) (blocks : List FactorBlock)
    (tailZeros : List (FactorBlock × List ℕ)) : List ℕ → List ℕ × ℕ
  | [] => ([], 1)
  | i :: rest =>
    let (ok1, st1) := checkAllBlocksDesc idx i blocks
    let (ok2, st2) := if ok1 then checkAllBlockZeros idx.pdS pdP i tailZeros else (false, 0)
    let (resR, stR) := filterCandidates idx pdP blocks tailZeros rest
    (if ok1 && ok2 then i :: resR else resR, st1 + st2 + stR)

private theorem filterCandidates_spec (idx : StringCPHIndex) (pdP : List ℕ)
    (blocks : List FactorBlock) (tailZeros : List (FactorBlock × List ℕ)) (bound : ℕ)
    (hb : ∀ p ∈ tailZeros, p.2.length ≤ bound) :
    ∀ cands : List ℕ,
      let res := filterCandidates idx pdP blocks tailZeros cands
      (∀ i, i ∈ res.1 ↔ i ∈ cands ∧
        (∀ b ∈ blocks,
          idx.tin.getD b.nodeId 0 ≤
            idx.tin.getD (idx.mrp.getD (idx.strLen - (i + b.offset)) 0) 0 ∧
          idx.tin.getD (idx.mrp.getD (idx.strLen - (i + b.offset)) 0) 0 <
            idx.tout.getD b.nodeId 0) ∧
        (∀ p ∈ tailZeros, ∀ z ∈ p.2,
          (if idx.pdS.getD (i + (p.1.offset + z)) 0 ≤ p.1.offset + z then
            idx.pdS.getD (i + (p.1.offset + z)) 0 else 0) = pdP.getD (p.1.offset + z) 0)) ∧
      (cands.Nodup → res.1.Nodup) ∧
      res.2 ≤ cands.length * (blocks.length + tailZeros.length * (bound + 1) + 2) + 1
  | [] => ⟨by simp [filterCandidates], fun _ => List.nodup_nil, by simp [filterCandidates]⟩
  | i :: rest => by
    have ih := filterCandidates_spec idx pdP blocks tailZeros bound hb rest
    have hc1 := checkAllBlocksDesc_spec idx i blocks
    rcases h1 : checkAllBlocksDesc idx i blocks with ⟨ok1, st1⟩
    rw [h1] at hc1; dsimp only at hc1
    have hc2 := checkAllBlockZeros_spec idx.pdS pdP i bound tailZeros hb
    rcases h2 : checkAllBlockZeros idx.pdS pdP i tailZeros with ⟨ok2, st2⟩
    rw [h2] at hc2; dsimp only at hc2
    rcases hr : filterCandidates idx pdP blocks tailZeros rest with ⟨resR, stR⟩
    rw [hr] at ih; dsimp only at ih
    dsimp only [filterCandidates]
    rw [h1]
    dsimp only
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      rw [hr]; dsimp only
      refine ⟨fun x => ?_, fun hnd => ih.2.1 (List.nodup_cons.mp hnd).2, ?_⟩
      · rw [ih.1 x, List.mem_cons]
        constructor
        · rintro ⟨hx, hA, hB⟩; exact ⟨Or.inr hx, hA, hB⟩
        · rintro ⟨rfl | hx, hA, hB⟩
          · exact absurd (hc1.1.mpr hA) (by simp)
          · exact ⟨hx, hA, hB⟩
      · rw [List.length_cons, Nat.succ_mul]; omega
    | true =>
      simp only [↓reduceIte, Bool.true_and]
      rw [h2, hr]; dsimp only
      cases ok2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun x => ?_, fun hnd => ih.2.1 (List.nodup_cons.mp hnd).2, ?_⟩
        · rw [ih.1 x, List.mem_cons]
          constructor
          · rintro ⟨hx, hA, hB⟩; exact ⟨Or.inr hx, hA, hB⟩
          · rintro ⟨rfl | hx, hA, hB⟩
            · exact absurd (hc2.1.mpr hB) (by simp)
            · exact ⟨hx, hA, hB⟩
        · rw [List.length_cons, Nat.succ_mul]; omega
      | true =>
        simp only [↓reduceIte]
        refine ⟨fun x => ?_, fun hnd => ?_, ?_⟩
        · rw [List.mem_cons, ih.1 x, List.mem_cons]
          constructor
          · rintro (rfl | ⟨hx, hA, hB⟩)
            · exact ⟨Or.inl rfl, hc1.1.mp rfl, hc2.1.mp rfl⟩
            · exact ⟨Or.inr hx, hA, hB⟩
          · rintro ⟨rfl | hx, hA, hB⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hA, hB⟩
        · obtain ⟨hni, hndr⟩ := List.nodup_cons.mp hnd
          exact List.nodup_cons.mpr ⟨fun hm => hni ((ih.1 i).mp hm).1, ih.2.1 hndr⟩
        · rw [List.length_cons, Nat.succ_mul]; omega

/-- **String Cartesian-tree Pattern Matcher (Theorem 4, `main.tex:1181-1188`)**:
finds all `0`-based occurrences of pattern `P` in `S` using `idx : StringCPHIndex` in
`O(m(σ_P + log(min{m, h})) + occ)` steps. -/
def matchString (idx : StringCPHIndex) (P : List α) : StringMatchResult :=
  let m := P.length
  let n := idx.strLen
  if m = 0 then
    { occurrences := List.range (n + 1), steps := n + 1 }
  else if n = 0 then
    { occurrences := [], steps := 1 }
  else
    let fr := factorizePattern P idx.edges idx.edgeStart
    match fr.blocks with
    | [] => { occurrences := [], steps := fr.steps + 1 }
    | [b] =>
      let u := b.nodeId
      let s := idx.tin.getD u 0
      let e := idx.tout.getD u 0
      let descNodes := (idx.eulerOrder.drop s).take (e - s)
      let condA := descNodes.map fun v => n - v
      let propAncs := collectNonRootAncs idx.parent m (idx.parent.getD u 0)
      let condB := (propAncs.filter fun v =>
        let mv := idx.mrp.getD v 0
        decide (s ≤ idx.tin.getD mv 0 ∧ idx.tin.getD mv 0 < e)).map fun v => n - v
      { occurrences := condA ++ condB
        steps := fr.steps + (e - s) + m + 2 }
    | b0 :: b1 :: rest =>
      let blocks := b0 :: b1 :: rest
      let bStar := minLenBlock blocks.dropLast
      let ancs := collectNonRootAncs idx.parent bStar.len bStar.nodeId
      let cands := (ancs.filter fun v =>
        decide (idx.mrp.getD v 0 = bStar.nodeId ∧
          bStar.offset ≤ n - v ∧ (n - v) - bStar.offset + m ≤ n)).map
        fun v => (n - v) - bStar.offset
      let tailBlocks := b1 :: rest
      let tailZeros := tailBlocks.map fun b => (b, blockZeroPositionsAux fr.pdP b.offset b.len)
      let (matched, filtSt) := filterCandidates idx fr.pdP blocks tailZeros cands
      { occurrences := matched
        steps := fr.steps + bStar.len + m + filtSt + 2 }

/-! ### Bridge & Helper Lemmas for Theorem 4 -/

/-- Bridge lemma: `StringCPHIndexSpec S idx` implies `ValidCPHTree (cph S) ...`. -/
theorem stringCPHIndex_validCPHTree {S : List α} {idx : StringCPHIndex}
    (hspec : StringCPHIndexSpec S idx) :
    ValidCPHTree (cph S) idx.parent idx.depth idx.edgeLabel idx.edges idx.edgeStart := by
  obtain ⟨_, _, _, _, hse_el, _, _, _, _, _, _, hpath, hdep, hpar, hrng, hslice, hexist,
    hstrict, _, _, _, _, _, _, _, _, _⟩ := hspec
  have hlen : (cph S).length = S.length + 1 := length_cph S
  refine ⟨by omega, nodup_cph S, ?_, fun u hu p hp => cph_prefix_closed S hu hp, ?_,
    fun u hu => hpath u (by omega),
    fun u hu => by rw [hdep u (by omega), hpath u (by omega)],
    fun u hu hu0 => by
      obtain ⟨h1, h2⟩ := hpar u (by omega) hu0; exact ⟨by omega, h2⟩,
    fun u hu => by
      obtain ⟨h1, h2⟩ := hrng u (by omega); exact ⟨h1, by omega⟩,
    fun u hu k hlo hhi => ?_,
    fun u hu v hv hv0 hpv => hexist u (by omega) v (by omega) hv0 hpv,
    fun u hu p q hlo hpq hhi => hstrict u (by omega) p q hlo hpq hhi⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact cph_zero S
  · intro u hu k hk
    obtain ⟨i, _, hpd⟩ := mem_cph_exists_substring S hu
    have hget : u.getD k 0 = (pd ((S.drop i).take u.length)).getD k 0 := by rw [← hpd]
    have hk' : k < (pd ((S.drop i).take u.length)).length := by rwa [← hpd]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some,
      getElem_pd] at hget
    rw [hget]
    exact pdAt_le _ k
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hslice u (by omega) k hlo hhi
    rw [hpath _ h3, hpath u (by omega)] at h6
    exact ⟨h1, h2, by omega, h4, h5, h6⟩

/-- Helper: `cphNode S i <+: cphMrp S i` for every `i < S.length`. -/
theorem cphNode_prefix_cphMrp (S : List α) {i : ℕ} (hi : i < S.length) :
    cphNode S i <+: cphMrp S i := by
  obtain ⟨hmem, _, hpref⟩ := cphNode_spec S hi
  exact (cphMrp_spec S hi).2.2.2 _ hmem hpref

/-- Helper: in `StringCPHIndex`, `cph[u] <+: pd (S.drop i)` iff `mrp[n - i]` is in `u`'s subtree. -/
theorem stringIndex_prefix_iff_mrp_desc {S : List α} {idx : StringCPHIndex}
    (hspec : StringCPHIndexSpec S idx) {u : ℕ} (hu : u < S.length + 1)
    {i : ℕ} (hi : i < S.length) :
    (cph S).getD u [] <+: pd (S.drop i) ↔
      idx.tin.getD u 0 ≤ idx.tin.getD (idx.mrp.getD (S.length - i) 0) 0 ∧
      idx.tin.getD (idx.mrp.getD (S.length - i) 0) 0 < idx.tout.getD u 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpath, _, _, _, _, _, _, hmrp, _, _, _, _, hanc,
    _, _, _⟩ := hspec
  obtain ⟨hm_lt, hm_path⟩ := hmrp i hi
  rw [← hanc u hu _ hm_lt, hpath u hu, hm_path]
  have hu_mem : (cph S).getD u [] ∈ cph S := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_cph]; omega),
      Option.getD_some]
    exact List.getElem_mem _
  obtain ⟨_, _, hm_pref, hm_max⟩ := cphMrp_spec S hi
  exact ⟨fun hp => hm_max _ hu_mem hp, fun hp => hp.trans hm_pref⟩

/-- Helper: in `StringCPHIndex`, `(cph S).getD v [] = (cph S).getD w []` implies `v = w`. -/
private theorem cph_getD_inj {S : List α} {v w : ℕ}
    (hv : v < S.length + 1) (hw : w < S.length + 1)
    (heq : (cph S).getD v [] = (cph S).getD w []) : v = w := by
  have hv' : v < (cph S).length := by rw [length_cph]; exact hv
  have hw' : w < (cph S).length := by rw [length_cph]; exact hw
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hv', List.getElem?_eq_getElem hw',
    Option.getD_some, Option.getD_some] at heq
  have hfin : (⟨v, hv'⟩ : Fin (cph S).length) = ⟨w, hw'⟩ :=
    (List.nodup_iff_injective_getElem.mp (nodup_cph S)) heq
  exact congrArg Fin.val hfin

/-- Helper: in `StringCPHIndex`, `cph[v] <+: cph[w]` implies `IsTreeAnc idx.parent v w`. -/
private theorem stringIndex_isTreeAnc_of_prefix {S : List α} {idx : StringCPHIndex}
    (hspec : StringCPHIndexSpec S idx) {v w : ℕ}
    (hv : v < S.length + 1) (hw : w < S.length + 1)
    (hpr : (cph S).getD v [] <+: (cph S).getD w []) :
    IsTreeAnc idx.parent v w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpath, hdep, hpar, _, _, _, _, _, _, _, _, _, _,
    _, _, _⟩ := hspec
  have hd0 : idx.depth.getD 0 0 = 0 := by
    rw [hdep 0 (by omega), hpath 0 (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_cph]; omega), Option.getD_some, cph_zero]; rfl
  have haux : ∀ d z, z < S.length + 1 → idx.depth.getD z 0 - idx.depth.getD v 0 ≤ d →
      (cph S).getD v [] <+: (cph S).getD z [] → IsTreeAnc idx.parent v z := by
    intro d
    induction d with
    | zero =>
      intro z hz hdz hprz
      have hdv : idx.depth.getD v 0 = ((cph S).getD v []).length := by
        rw [hdep v hv, hpath v hv]
      have hdz' : idx.depth.getD z 0 = ((cph S).getD z []).length := by
        rw [hdep z hz, hpath z hz]
      have hle := hprz.length_le
      obtain ⟨r, hr⟩ := hprz
      have hrl : r.length = 0 := by
        have := congrArg List.length hr; rw [List.length_append] at this; omega
      rw [List.eq_nil_of_length_eq_zero hrl, List.append_nil] at hr
      have heq := cph_getD_inj hv hz hr
      subst heq; exact IsTreeAnc.refl _
    | succ d ih =>
      intro z hz hdz hprz
      by_cases hle0 : idx.depth.getD z 0 ≤ idx.depth.getD v 0
      · exact ih z hz (by omega) hprz
      · have hz0 : z ≠ 0 := by intro h0; subst h0; rw [hd0] at hle0; omega
        obtain ⟨hpzN, hpz_d⟩ := hpar z hz hz0
        have hnp_z := @nodePath_eq_parent_append idx.parent idx.depth idx.edgeLabel z hz0 hpz_d
        rw [hpath z hz, hpath _ hpzN] at hnp_z
        have hpr_p : (cph S).getD v [] <+: (cph S).getD (idx.parent.getD z 0) [] := by
          obtain ⟨r, hr⟩ := hprz
          have hr_ne : r ≠ [] := by
            intro h; rw [h, List.append_nil] at hr
            have := congrArg List.length hr
            rw [← hpath v hv, ← hdep v hv, ← hpath z hz, ← hdep z hz] at this; omega
          have hdl := congrArg List.dropLast hr
          rw [List.dropLast_append_of_ne_nil hr_ne, hnp_z, List.dropLast_concat] at hdl
          exact ⟨r.dropLast, hdl⟩
        exact IsTreeAnc.step hz0 (ih _ hpzN (by omega) hpr_p)
  exact haux (idx.depth.getD w 0) w hw (Nat.sub_le _ _) hpr

/-- Helper for Case `k = 1` of Theorem 4. -/
private theorem matchString_case_one {S P : List α} {idx : StringCPHIndex}
    (hspec : StringCPHIndexSpec S idx) (hm0 : P.length ≠ 0) (hn0 : S.length ≠ 0)
    {b : FactorBlock}
    (hb_part : BlocksPartition [b] 0 P.length)
    (hb_node : b.nodeId < (cph S).length)
    (hb_path : (cph S).getD b.nodeId [] = pd ((P.drop b.offset).take b.len)) :
    let u := b.nodeId
    let s := idx.tin.getD u 0
    let e := idx.tout.getD u 0
    let condA := ((idx.eulerOrder.drop s).take (e - s)).map fun v => S.length - v
    let propAncs := collectNonRootAncs idx.parent P.length (idx.parent.getD u 0)
    let condB := (propAncs.filter fun v =>
      let mv := idx.mrp.getD v 0
      decide (s ≤ idx.tin.getD mv 0 ∧ idx.tin.getD mv 0 < e)).map fun v => S.length - v
    (condA ++ condB).Nodup ∧
    (∀ i, i ∈ condA ++ condB ↔ i ∈ stringOccurrences S P) ∧
    e - s ≤ (stringOccurrences S P).length := by
  have hspec_copy := hspec
  obtain ⟨_, _, _, _, _, _, _, heul_l, _, _, _, hpath, hdep, hpar, _, _, _, _, _,
    heul_nd, heul_mem, htin_rng, htin_idx, hanc, _, _, _⟩ := hspec
  obtain ⟨hoff0, _, hlen_eq⟩ := hb_part
  have hblen : b.len = P.length := by rw [blocksPartition_nil_iff] at hlen_eq; omega
  have hupath : (cph S).getD b.nodeId [] = pd P := by
    rw [hb_path, hoff0, hblen, List.drop_zero, List.take_length]
  have huN : b.nodeId < S.length + 1 := by rw [length_cph] at hb_node; exact hb_node
  have hu0 : b.nodeId ≠ 0 := by
    intro h0; rw [h0, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_cph]; omega), Option.getD_some, cph_zero] at hupath
    have := congrArg List.length hupath; rw [length_pd] at this; simp at this; omega
  set u := b.nodeId
  set s := idx.tin.getD u 0
  set e := idx.tout.getD u 0
  obtain ⟨hse, heN⟩ := htin_rng u huN
  set descNodes := (idx.eulerOrder.drop s).take (e - s)
  have hdesc_len : descNodes.length = e - s := by
    rw [List.length_take, List.length_drop, heul_l]; omega
  have hdesc_nd : descNodes.Nodup := heul_nd.drop.take
  have hdesc_mem : ∀ v, v ∈ descNodes ↔ v < S.length + 1 ∧
      (cph S).getD u [] <+: (cph S).getD v [] := by
    intro v
    constructor
    · intro hv
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hv
      have hj_lt : s + j < S.length + 1 := by omega
      have hv_eq : v = idx.eulerOrder.getD (s + j) 0 := by
        symm
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [← hget, List.getElem_take, List.getElem_drop]
      have hvN : v < S.length + 1 := by
        rw [← heul_mem, hv_eq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem _
      have htin_v : idx.tin.getD v 0 = s + j := by rw [hv_eq]; exact htin_idx (s + j) hj_lt
      have hpr := (hanc u huN v hvN).mpr ⟨by omega, by omega⟩
      rw [hpath u huN, hpath v hvN] at hpr
      exact ⟨hvN, hpr⟩
    · rintro ⟨hvN, hpr⟩
      rw [← hpath u huN, ← hpath v hvN, hanc u huN v hvN] at hpr
      have ht_lt : idx.tin.getD v 0 < S.length + 1 := by omega
      have hv_ord : idx.eulerOrder.getD (idx.tin.getD v 0) 0 = v := by
        have hmem_v : v ∈ idx.eulerOrder := (heul_mem v).mpr hvN
        obtain ⟨t, ht, hgt⟩ := List.mem_iff_getElem.mp hmem_v
        have hord_t : idx.eulerOrder.getD t 0 = v := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some, hgt]
        have htv : idx.tin.getD v 0 = t := by
          have := htin_idx t (by omega); rwa [hord_t] at this
        rwa [htv]
      rw [List.mem_iff_getElem]
      refine ⟨idx.tin.getD v 0 - s, by omega, ?_⟩
      rw [List.getElem_take, List.getElem_drop]
      have hidx_eq : s + (idx.tin.getD v 0 - s) = idx.tin.getD v 0 := by omega
      have hget_ord : idx.eulerOrder[idx.tin.getD v 0]'(by omega) = v := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          Option.getD_some] at hv_ord
        exact hv_ord
      convert hget_ord using 2
  have hdesc_ne0 : ∀ v ∈ descNodes, 1 ≤ v ∧ v < S.length + 1 := by
    intro v hv
    obtain ⟨hvN, hpr⟩ := (hdesc_mem v).mp hv
    refine ⟨?_, hvN⟩
    by_contra h0
    have hv0 : v = 0 := by omega
    subst hv0
    have h0c : (cph S).getD 0 [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_cph]; omega),
        Option.getD_some]; exact cph_zero S
    change (cph S).getD b.nodeId [] <+: (cph S).getD 0 [] at hpr
    rw [h0c, hupath] at hpr
    have := hpr.length_le; rw [length_pd, List.length_nil] at this; omega
  have hd0 : idx.depth.getD 0 0 = 0 := by
    rw [hdep 0 (by omega), hpath 0 (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_cph]; omega), Option.getD_some, cph_zero]; rfl
  obtain ⟨hpuN, hpud⟩ := hpar u huN hu0
  have hdu : idx.depth.getD u 0 = P.length := by
    rw [hdep u huN, hpath u huN, hupath, length_pd]
  have hancs_spec := collectNonRootAncs_spec hd0 hpar P.length (idx.parent.getD u 0) hpuN (by omega)
  dsimp only at hancs_spec
  set propAncs := collectNonRootAncs idx.parent P.length (idx.parent.getD u 0)
  obtain ⟨_, hpa_nd, hpa_mem, hpa_comp⟩ := hancs_spec
  have hpa_iff : ∀ v, v ∈ propAncs ↔
      1 ≤ v ∧ v < S.length + 1 ∧ (cph S).getD v [] <+: (cph S).getD u [] ∧ v ≠ u := by
    intro v
    constructor
    · intro hv
      obtain ⟨hv1, hvN, hvd, hva⟩ := hpa_mem v hv
      have hvu_anc : IsTreeAnc idx.parent v u := IsTreeAnc.step hu0 hva
      have haux : ∀ w, w < S.length + 1 → IsTreeAnc idx.parent v w →
          nodePath idx.parent idx.depth idx.edgeLabel v <+:
            nodePath idx.parent idx.depth idx.edgeLabel w := by
        intro w hw ha
        induction ha with
        | refl => exact List.prefix_refl _
        | @step w' hw' _ ih =>
          obtain ⟨hp', hd'⟩ := hpar w' hw hw'
          exact (ih hp').trans ((@nodePath_eq_parent_append idx.parent idx.depth idx.edgeLabel
            w' hw' hd') ▸ List.prefix_append _ _)
      have hvu_pr := haux u huN hvu_anc
      rw [hpath v hvN, hpath u huN] at hvu_pr
      exact ⟨hv1, hvN, hvu_pr, by intro heq; subst heq; omega⟩
    · rintro ⟨hv1, hvN, hvpr, hvne⟩
      have hv_lt_len : ((cph S).getD v []).length < ((cph S).getD u []).length := by
        have hle := hvpr.length_le
        refine lt_of_le_of_ne hle fun heq => hvne ?_
        obtain ⟨r, hr⟩ := hvpr
        have hrl : r.length = 0 := by
          have := congrArg List.length hr; rw [List.length_append] at this; omega
        rw [List.eq_nil_of_length_eq_zero hrl, List.append_nil] at hr
        exact cph_getD_inj hvN huN hr
      have hv_pr_p : (cph S).getD v [] <+: (cph S).getD (idx.parent.getD u 0) [] := by
        have hnp_u := @nodePath_eq_parent_append idx.parent idx.depth idx.edgeLabel u hu0 hpud
        rw [hpath u huN, hpath _ hpuN] at hnp_u
        obtain ⟨r, hr⟩ := hvpr
        have hr_ne : r ≠ [] := by
          intro h; rw [h, List.append_nil] at hr; have := congrArg List.length hr; omega
        have hdl := congrArg List.dropLast hr
        rw [List.dropLast_append_of_ne_nil hr_ne, hnp_u, List.dropLast_concat] at hdl
        exact ⟨r.dropLast, hdl⟩
      exact hpa_comp v hv1 hvN (stringIndex_isTreeAnc_of_prefix hspec_copy hvN hpuN hv_pr_p)
  set condA := descNodes.map fun v => S.length - v
  set filtB := propAncs.filter fun v =>
    let mv := idx.mrp.getD v 0
    decide (s ≤ idx.tin.getD mv 0 ∧ idx.tin.getD mv 0 < e)
  set condB := filtB.map fun v => S.length - v
  have hmem_occ : ∀ i, i ∈ condA ++ condB ↔ i ∈ stringOccurrences S P := by
    intro i
    rw [mem_stringOccurrences_iff, ctMatch_iff_pd_eq, List.mem_append]
    constructor
    · rintro (hA | hB)
      · rw [List.mem_map] at hA
        obtain ⟨v, hv, rfl⟩ := hA
        obtain ⟨hv1, hvN⟩ := hdesc_ne0 v hv
        have hpr := ((hdesc_mem v).mp hv).2
        have hv_le : v ≤ S.length := Nat.le_of_lt_succ hvN
        have hi_lt : S.length - v < S.length := Nat.sub_lt (Nat.pos_of_ne_zero hn0) hv1
        have hsub : S.length - (S.length - v) = v := Nat.sub_sub_self hv_le
        have hcv : (cph S).getD v [] = cphNode S (S.length - v) := by
          have hc := cph_getD_sub_eq_cphNode S (i := S.length - v) hi_lt
          rwa [hsub] at hc
        have hpref_pd : pd P <+: pd (S.drop (S.length - v)) :=
          (hupath ▸ hpr).trans (hcv ▸ (cphNode_spec S hi_lt).2.2)
        have hlen := hpref_pd.length_le
        rw [length_pd, length_pd, List.length_drop] at hlen
        refine ⟨Nat.add_le_of_le_sub' (Nat.sub_le S.length v) hlen, ?_⟩
        rw [pd_take]
        obtain ⟨r, hr⟩ := hpref_pd
        rw [← hr, List.take_left' (length_pd P)]
      · rw [List.mem_map] at hB
        obtain ⟨v, hv, rfl⟩ := hB
        rw [List.mem_filter, decide_eq_true_eq] at hv
        obtain ⟨hv1, hvN, _, _⟩ := (hpa_iff v).mp hv.1
        have hv_le : v ≤ S.length := Nat.le_of_lt_succ hvN
        have hi_lt : S.length - v < S.length := Nat.sub_lt (Nat.pos_of_ne_zero hn0) hv1
        have hsub : S.length - (S.length - v) = v := Nat.sub_sub_self hv_le
        have hmrp_desc :
            idx.tin.getD u 0 ≤ idx.tin.getD (idx.mrp.getD (S.length - (S.length - v)) 0) 0 ∧
            idx.tin.getD (idx.mrp.getD (S.length - (S.length - v)) 0) 0 < idx.tout.getD u 0 := by
          rw [hsub]; exact hv.2
        have hpref_pd : pd P <+: pd (S.drop (S.length - v)) :=
          hupath ▸ (stringIndex_prefix_iff_mrp_desc hspec_copy huN hi_lt).mpr hmrp_desc
        have hlen := hpref_pd.length_le
        rw [length_pd, length_pd, List.length_drop] at hlen
        refine ⟨Nat.add_le_of_le_sub' (Nat.sub_le S.length v) hlen, ?_⟩
        rw [pd_take]
        obtain ⟨r, hr⟩ := hpref_pd
        rw [← hr, List.take_left' (length_pd P)]
    · rintro ⟨hi_le, hpd_eq⟩
      have hi_lt : i < S.length :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hm0)) hi_le
      have hpref_pd : (cph S).getD u [] <+: pd (S.drop i) := by
        rw [hupath, ← hpd_eq, pd_take]
        exact List.take_prefix _ _
      set v := S.length - i
      have hv1 : 1 ≤ v := Nat.sub_pos_of_lt hi_lt
      have hvN : v < S.length + 1 := Nat.lt_succ_of_le (Nat.sub_le S.length i)
      have hsub_i : S.length - v = i := Nat.sub_sub_self (Nat.le_of_lt hi_lt)
      have hcv : (cph S).getD v [] = cphNode S i := cph_getD_sub_eq_cphNode S hi_lt
      have hv_pref : (cph S).getD v [] <+: pd (S.drop i) := hcv ▸ (cphNode_spec S hi_lt).2.2
      rcases le_or_gt ((cph S).getD u []).length ((cph S).getD v []).length with hge | hlt
      · left
        have hu_pr_v : (cph S).getD u [] <+: (cph S).getD v [] := by
          obtain ⟨r1, hr1⟩ := hpref_pd
          obtain ⟨r2, hr2⟩ := hv_pref
          have htake1 : (pd (S.drop i)).take ((cph S).getD u []).length = (cph S).getD u [] := by
            rw [← hr1, List.take_left]
          have htake2 : (pd (S.drop i)).take ((cph S).getD v []).length = (cph S).getD v [] := by
            rw [← hr2, List.take_left]
          have htk : ((pd (S.drop i)).take ((cph S).getD v []).length).take
              ((cph S).getD u []).length = (pd (S.drop i)).take ((cph S).getD u []).length := by
            rw [List.take_take, Nat.min_eq_left hge]
          rw [← htake1, ← htake2, ← htk]
          exact List.take_prefix _ _
        exact List.mem_map.mpr ⟨v, (hdesc_mem v).mpr ⟨hvN, hu_pr_v⟩, hsub_i⟩
      · right
        have hv_pr_u : (cph S).getD v [] <+: (cph S).getD u [] := by
          obtain ⟨r1, hr1⟩ := hpref_pd
          obtain ⟨r2, hr2⟩ := hv_pref
          have htake1 : (pd (S.drop i)).take ((cph S).getD u []).length = (cph S).getD u [] := by
            rw [← hr1, List.take_left]
          have htake2 : (pd (S.drop i)).take ((cph S).getD v []).length = (cph S).getD v [] := by
            rw [← hr2, List.take_left]
          have htk : ((pd (S.drop i)).take ((cph S).getD u []).length).take
              ((cph S).getD v []).length = (pd (S.drop i)).take ((cph S).getD v []).length := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
          rw [← htake1, ← htake2, ← htk]
          exact List.take_prefix _ _
        have hvne : v ≠ u := fun heq => Nat.ne_of_lt hlt (by rw [heq])
        have hmrp_desc := (stringIndex_prefix_iff_mrp_desc hspec_copy huN hi_lt).mp hpref_pd
        exact List.mem_map.mpr ⟨v, List.mem_filter.mpr
          ⟨(hpa_iff v).mpr ⟨hv1, hvN, hv_pr_u, hvne⟩, decide_eq_true hmrp_desc⟩, hsub_i⟩
  have hcondA_nd : condA.Nodup := by
    rw [List.nodup_map_iff_inj_on hdesc_nd]
    intro v1 hv1 v2 hv2 heq
    have h1 := Nat.le_of_lt_succ (hdesc_ne0 v1 hv1).2
    have h2 := Nat.le_of_lt_succ (hdesc_ne0 v2 hv2).2
    rw [← Nat.sub_sub_self h1, ← Nat.sub_sub_self h2, heq]
  have hcondB_nd : condB.Nodup := by
    rw [List.nodup_map_iff_inj_on (hpa_nd.filter _)]
    intro v1 hv1 v2 hv2 heq
    have h1 := Nat.le_of_lt_succ ((hpa_iff v1).mp (List.mem_filter.mp hv1).1).2.1
    have h2 := Nat.le_of_lt_succ ((hpa_iff v2).mp (List.mem_filter.mp hv2).1).2.1
    rw [← Nat.sub_sub_self h1, ← Nat.sub_sub_self h2, heq]
  have hdisj : ∀ x ∈ condA, x ∉ condB := by
    intro x hxA hxB
    rw [List.mem_map] at hxA hxB
    obtain ⟨v1, hv1, rfl⟩ := hxA
    obtain ⟨v2, hv2, hv2eq⟩ := hxB
    have hb1 := hdesc_ne0 v1 hv1
    have hb2 := (hpa_iff v2).mp (List.mem_filter.mp hv2).1
    have hveq : v1 = v2 := by
      rw [← Nat.sub_sub_self (Nat.le_of_lt_succ hb1.2),
        ← Nat.sub_sub_self (Nat.le_of_lt_succ hb2.2.1), hv2eq]
    subst hveq
    have hpr1 := ((hdesc_mem v1).mp hv1).2
    have hpr2 := hb2.2.2.1
    have hlen2 := hpr2.length_le
    obtain ⟨r, hr⟩ := hpr1
    have hadd := congrArg List.length hr
    rw [List.length_append] at hadd
    have hle0 : ((cph S).getD u []).length + r.length ≤ ((cph S).getD u []).length + 0 := by
      rw [hadd, Nat.add_zero]; exact hlen2
    have hrl : r.length = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left hle0)
    rw [List.eq_nil_of_length_eq_zero hrl, List.append_nil] at hr
    exact hb2.2.2.2 (cph_getD_inj huN hb1.2 hr).symm
  have hnd_all : (condA ++ condB).Nodup :=
    List.nodup_append.mpr ⟨hcondA_nd, hcondB_nd, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  have hocc_ge : e - s ≤ (stringOccurrences S P).length := by
    have hsub : condA.toFinset ⊆ (stringOccurrences S P).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact (hmem_occ x).mp (List.mem_append_left _ hx)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hcondA_nd,
      List.toFinset_card_of_nodup (nodup_stringOccurrences S P),
      List.length_map, hdesc_len] at hcard
    exact hcard
  exact ⟨hnd_all, hmem_occ, hocc_ge⟩

/-- Helper: every block in `bs.dropLast` ends strictly before `P.length`. -/
private theorem dropLast_block_end_lt {m : ℕ} :
    ∀ (l : List FactorBlock) (s : ℕ),
      BlocksPartition l s m → (hne : l ≠ []) →
      ∀ b ∈ l.dropLast, b.offset + b.len ≤ m - (l.getLast hne).len
  | [], _, _, hne => absurd rfl hne
  | bh :: bt, s, hp, _ => by
    intro b hb
    cases bt with
    | nil => simp at hb
    | cons bh2 bt2 =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons] at hb
      simp only [List.getLast_cons (List.cons_ne_nil _ _)]
      obtain ⟨hoff_h, _, hp_t⟩ := hp
      rcases hb with rfl | hbt
      · have hle_t := (blocksPartition_sum_len hp_t).1
        have hsum_t := (blocksPartition_sum_len hp_t).2
        have hlast_le : ((bh2 :: bt2).getLast (List.cons_ne_nil _ _)).len ≤
            ((bh2 :: bt2).map fun x => x.len).sum :=
          mem_le_list_sum _ _ (List.mem_map.mpr ⟨_, List.getLast_mem _, rfl⟩)
        omega
      · exact dropLast_block_end_lt (bh2 :: bt2) (s + bh.len) hp_t (List.cons_ne_nil _ _) b hbt

/-- Soundness helper for Case `k ≥ 2` of Theorem 4. -/
private theorem case_multi_sound {S P : List α} {idx : StringCPHIndex}
    (hspec : StringCPHIndexSpec S idx)
    {b0 b1 : FactorBlock} {rest' : List FactorBlock}
    (hpart : BlocksPartition (b0 :: b1 :: rest') 0 P.length)
    (hblocks : ∀ b ∈ b0 :: b1 :: rest', b.nodeId < (cph S).length ∧
      (cph S).getD b.nodeId [] = pd ((P.drop b.offset).take b.len) ∧
      (b.offset + b.len < P.length → pd ((P.drop b.offset).take (b.len + 1)) ∉ cph S))
    {pos : ℕ} (hpos_le : pos + P.length ≤ S.length)
    (hbl_ok : ∀ b ∈ b0 :: b1 :: rest',
      idx.tin.getD b.nodeId 0 ≤
        idx.tin.getD (idx.mrp.getD (idx.strLen - (pos + b.offset)) 0) 0 ∧
      idx.tin.getD (idx.mrp.getD (idx.strLen - (pos + b.offset)) 0) 0 <
        idx.tout.getD b.nodeId 0)
    (hzr_ok : ∀ p ∈ ((b1 :: rest').map fun b => (b, blockZeroPositionsAux (pd P) b.offset b.len)),
      ∀ z ∈ p.2,
        (if idx.pdS.getD (pos + (p.1.offset + z)) 0 ≤ p.1.offset + z then
          idx.pdS.getD (pos + (p.1.offset + z)) 0 else 0) =
        (pd P).getD (p.1.offset + z) 0) :
    pd ((S.drop pos).take P.length) = pd P := by
  have hstrLen : idx.strLen = S.length := hspec.1
  have hpdS : idx.pdS = pd S := hspec.2.2.2.2.2.2.2.2.2.2.1
  have hX_eq := pd_take_eq_of_blocks (X := S.drop pos) (P := P) (blocks := b0 :: b1 :: rest')
    (m := P.length) (by rw [List.length_drop]; omega) (le_refl _)
    (List.cons_ne_nil _ _) hpart ?_ ?_
  · rwa [List.take_length] at hX_eq
  · intro b hb
    have hbb := blocksPartition_mem_bounds hpart b hb
    obtain ⟨hbN, hbp, _⟩ := hblocks b hb
    have hbN' : b.nodeId < S.length + 1 := by rw [length_cph] at hbN; exact hbN
    have hbl_b := hbl_ok b hb
    rw [hstrLen] at hbl_b
    have hpb_lt : pos + b.offset < S.length := by
      have h1 := hbb.2.1; have h2 := hbb.2.2; omega
    have hpref := (stringIndex_prefix_iff_mrp_desc hspec hbN' hpb_lt).mpr hbl_b
    rw [hbp] at hpref
    obtain ⟨r, hr⟩ := hpref
    have hlen_b : (pd ((P.drop b.offset).take b.len)).length = b.len := by
      rw [length_pd, List.length_take, List.length_drop]; have := hbb.2.2; omega
    rw [List.drop_drop, pd_take, ← hr, List.take_left' hlen_b]
  · intro b hb z hz
    have hb_in : b ∈ b0 :: b1 :: rest' := List.mem_cons_of_mem b0 hb
    have hbb := blocksPartition_mem_bounds hpart b hb_in
    have hp_mem : (b, blockZeroPositionsAux (pd P) b.offset b.len) ∈
        ((b1 :: rest').map fun x => (x, blockZeroPositionsAux (pd P) x.offset x.len)) :=
      List.mem_map.mpr ⟨b, hb, rfl⟩
    have hz' : z ∈ blockZeroPositionsAux (pd P) b.offset b.len := by
      rwa [blockZeroPositionsAux_spec P b.offset b.len hbb.2.2]
    have hchk := hzr_ok _ hp_mem z hz'
    dsimp only at hchk
    have hz_lt : z < b.len := by
      have := ((mem_zeroPositions_iff _ z).mp hz).1
      rw [length_pd, List.length_take, List.length_drop] at this; have := hbb.2.2; omega
    have hboz_lt : b.offset + z < P.length := by have := hbb.2.2; omega
    have hpos_boz_lt : pos + (b.offset + z) < S.length := by omega
    have hpdS_get : idx.pdS.getD (pos + (b.offset + z)) 0 = pdAt S (pos + (b.offset + z)) := by
      rw [hpdS, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_pd]; exact hpos_boz_lt),
        Option.getD_some, getElem_pd]
    have hpdP_get : (pd P).getD (b.offset + z) 0 = pdAt P (b.offset + z) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_pd]; exact hboz_lt),
        Option.getD_some, getElem_pd]
    rw [hpdS_get, hpdP_get] at hchk
    rw [pdAt_drop, hchk]

/-- Completeness helper for Case `k ≥ 2` of Theorem 4. -/
private theorem case_multi_complete {S P : List α} {idx : StringCPHIndex}
    (hspec : StringCPHIndexSpec S idx)
    {b0 b1 : FactorBlock} {rest' : List FactorBlock}
    (hpart : BlocksPartition (b0 :: b1 :: rest') 0 P.length)
    (hblocks : ∀ b ∈ b0 :: b1 :: rest', b.nodeId < (cph S).length ∧
      (cph S).getD b.nodeId [] = pd ((P.drop b.offset).take b.len) ∧
      (b.offset + b.len < P.length → pd ((P.drop b.offset).take (b.len + 1)) ∉ cph S))
    {bStar : FactorBlock}
    (hbStar_in_bs : bStar ∈ b0 :: b1 :: rest')
    (hbS_strict : bStar.offset + bStar.len < P.length)
    {ancs : List ℕ}
    (hancs_comp : ∀ v, 1 ≤ v → v < S.length + 1 → IsTreeAnc idx.parent v bStar.nodeId → v ∈ ancs)
    {i : ℕ} (hi_le : i + P.length ≤ S.length)
    (hpd_eq : pd ((S.drop i).take P.length) = pd P) :
    (∃ v ∈ ancs,
      idx.mrp.getD v 0 = bStar.nodeId ∧
      bStar.offset ≤ S.length - v ∧
      (S.length - v) - bStar.offset + P.length ≤ S.length ∧
      (S.length - v) - bStar.offset = i) ∧
    (∀ b ∈ b0 :: b1 :: rest',
      idx.tin.getD b.nodeId 0 ≤
        idx.tin.getD (idx.mrp.getD (idx.strLen - (i + b.offset)) 0) 0 ∧
      idx.tin.getD (idx.mrp.getD (idx.strLen - (i + b.offset)) 0) 0 <
        idx.tout.getD b.nodeId 0) ∧
    (∀ p ∈ ((b1 :: rest').map fun b => (b, blockZeroPositionsAux (pd P) b.offset b.len)),
      ∀ z ∈ p.2,
        (if idx.pdS.getD (i + (p.1.offset + z)) 0 ≤ p.1.offset + z then
          idx.pdS.getD (i + (p.1.offset + z)) 0 else 0) =
        (pd P).getD (p.1.offset + z) 0) := by
  have hstrLen : idx.strLen = S.length := hspec.1
  have hpdS : idx.pdS = pd S := hspec.2.2.2.2.2.2.2.2.2.2.1
  have hpath := hspec.2.2.2.2.2.2.2.2.2.2.2.1
  have hmrp := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hbS_node, hbS_path, hbS_max⟩ := hblocks bStar hbStar_in_bs
  have hbS_bounds := blocksPartition_mem_bounds hpart bStar hbStar_in_bs
  have hbS_N : bStar.nodeId < S.length + 1 := by rw [length_cph] at hbS_node; exact hbS_node
  have hj_lt : i + bStar.offset < S.length := by have := hbS_bounds.2.1; omega
  have hv1 : 1 ≤ S.length - (i + bStar.offset) := by omega
  have hvN : S.length - (i + bStar.offset) < S.length + 1 := by omega
  have hj_match_len : pd ((S.drop (i + bStar.offset)).take bStar.len) =
      pd ((P.drop bStar.offset).take bStar.len) := by
    have h1 := pd_drop_congr hpd_eq bStar.offset
    have h2 := congrArg (List.take bStar.len) h1
    rw [← pd_take, ← pd_take, List.drop_take, List.take_take,
      Nat.min_eq_left (by omega : bStar.len ≤ P.length - bStar.offset), List.drop_drop] at h2
    exact h2
  have hj_match_succ : pd ((S.drop (i + bStar.offset)).take (bStar.len + 1)) =
      pd ((P.drop bStar.offset).take (bStar.len + 1)) := by
    have h1 := pd_drop_congr hpd_eq bStar.offset
    have h2 := congrArg (List.take (bStar.len + 1)) h1
    rw [← pd_take, ← pd_take, List.drop_take, List.take_take,
      Nat.min_eq_left (by omega : bStar.len + 1 ≤ P.length - bStar.offset),
      List.drop_drop] at h2
    exact h2
  have hmrp_eq_path : cphMrp S (i + bStar.offset) = (cph S).getD bStar.nodeId [] := by
    obtain ⟨hm_mem, _, hm_pref, hm_max⟩ := cphMrp_spec S hj_lt
    have hbS_mem : (cph S).getD bStar.nodeId [] ∈ cph S := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbS_node, Option.getD_some]
      exact List.getElem_mem hbS_node
    have hbS_pr : (cph S).getD bStar.nodeId [] <+: pd (S.drop (i + bStar.offset)) := by
      rw [hbS_path, ← hj_match_len, pd_take]; exact List.take_prefix _ _
    have hle_pr := hm_max _ hbS_mem hbS_pr
    have hlen_le : (cphMrp S (i + bStar.offset)).length ≤ bStar.len := by
      by_contra hgt
      have hsucc_mem : (cphMrp S (i + bStar.offset)).take (bStar.len + 1) ∈ cph S :=
        cph_prefix_closed S hm_mem (List.take_prefix _ _)
      have hsucc_eq : (cphMrp S (i + bStar.offset)).take (bStar.len + 1) =
          pd ((P.drop bStar.offset).take (bStar.len + 1)) := by
        obtain ⟨r, hr⟩ := hm_pref
        rw [← hj_match_succ, pd_take, ← hr, List.take_append_of_le_length (by omega)]
      exact hbS_max hbS_strict (hsucc_eq ▸ hsucc_mem)
    obtain ⟨r, hr⟩ := hle_pr
    have hlen_bS : ((cph S).getD bStar.nodeId []).length = bStar.len := by
      rw [hbS_path, length_pd, List.length_take, List.length_drop]; omega
    have hrl : r.length = 0 := by
      have := congrArg List.length hr; rw [List.length_append] at this; omega
    rw [List.eq_nil_of_length_eq_zero hrl, List.append_nil] at hr
    exact hr.symm
  have hmrp_id : idx.mrp.getD (S.length - (i + bStar.offset)) 0 = bStar.nodeId := by
    obtain ⟨hm_lt, hm_path⟩ := hmrp (i + bStar.offset) hj_lt
    rw [hpath _ hm_lt] at hm_path
    exact cph_getD_inj hm_lt hbS_N (hm_path.trans hmrp_eq_path)
  have hv_pref_bS : (cph S).getD (S.length - (i + bStar.offset)) [] <+:
      (cph S).getD bStar.nodeId [] := by
    rw [cph_getD_sub_eq_cphNode S hj_lt, ← hmrp_eq_path]
    exact cphNode_prefix_cphMrp S hj_lt
  have hv_tree_anc := stringIndex_isTreeAnc_of_prefix hspec hvN hbS_N hv_pref_bS
  refine ⟨⟨S.length - (i + bStar.offset), hancs_comp _ hv1 hvN hv_tree_anc,
    hmrp_id, by omega, by omega, by omega⟩, ?_, ?_⟩
  · intro b hb
    have hbb := blocksPartition_mem_bounds hpart b hb
    obtain ⟨hbN, hbp, _⟩ := hblocks b hb
    have hbN' : b.nodeId < S.length + 1 := by rw [length_cph] at hbN; exact hbN
    have hib_lt : i + b.offset < S.length := by have := hbb.2.1; have := hbb.2.2; omega
    rw [hstrLen]
    refine (stringIndex_prefix_iff_mrp_desc hspec hbN' hib_lt).mp ?_
    have h1 := pd_drop_congr hpd_eq b.offset
    have h2 := congrArg (List.take b.len) h1
    rw [← pd_take, ← pd_take, List.drop_take, List.take_take,
      Nat.min_eq_left (by have := hbb.2.2; omega : b.len ≤ P.length - b.offset),
      List.drop_drop] at h2
    rw [hbp, ← h2, pd_take]
    exact List.take_prefix _ _
  · intro p hp z hz
    rw [List.mem_map] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    have hb_in : b ∈ b0 :: b1 :: rest' := List.mem_cons_of_mem b0 hb
    have hbb := blocksPartition_mem_bounds hpart b hb_in
    dsimp only at hz ⊢
    rw [blockZeroPositionsAux_spec P b.offset b.len hbb.2.2] at hz
    have hz_lt : z < b.len := by
      have := ((mem_zeroPositions_iff _ z).mp hz).1
      rw [length_pd, List.length_take, List.length_drop] at this; have := hbb.2.2; omega
    have hboz_lt : b.offset + z < P.length := by have := hbb.2.2; omega
    have hi_boz_lt : i + (b.offset + z) < S.length := by omega
    have hpdS_get : idx.pdS.getD (i + (b.offset + z)) 0 = pdAt S (i + (b.offset + z)) := by
      rw [hpdS, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_pd]; exact hi_boz_lt),
        Option.getD_some, getElem_pd]
    have hpdP_get : (pd P).getD (b.offset + z) 0 = pdAt P (b.offset + z) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_pd]; exact hboz_lt),
        Option.getD_some, getElem_pd]
    rw [hpdS_get, hpdP_get, ← pdAt_drop S i (b.offset + z)]
    have hget : (pd ((S.drop i).take P.length))[b.offset + z]'(by
        rw [length_pd, List.length_take, List.length_drop]; omega) =
        (pd P)[b.offset + z]'(by rw [length_pd]; exact hboz_lt) := by simp [hpd_eq]
    rw [getElem_pd, getElem_pd, pdAt_take _ hboz_lt] at hget
    exact hget

/-- Helper for Case `k ≥ 2` of Theorem 4. -/
private theorem matchString_case_multi {S P : List α} {idx : StringCPHIndex}
    (hspec : StringCPHIndexSpec S idx)
    {b0 b1 : FactorBlock} {rest' : List FactorBlock}
    (hpart : BlocksPartition (b0 :: b1 :: rest') 0 P.length)
    (hblocks : ∀ b ∈ b0 :: b1 :: rest', b.nodeId < (cph S).length ∧
      (cph S).getD b.nodeId [] = pd ((P.drop b.offset).take b.len) ∧
      (b.offset + b.len < P.length → pd ((P.drop b.offset).take (b.len + 1)) ∉ cph S)) :
    let bs := b0 :: b1 :: rest'
    let bStar := minLenBlock bs.dropLast
    let ancs := collectNonRootAncs idx.parent bStar.len bStar.nodeId
    let cands := (ancs.filter fun v =>
      decide (idx.mrp.getD v 0 = bStar.nodeId ∧
        bStar.offset ≤ S.length - v ∧ (S.length - v) - bStar.offset + P.length ≤ S.length)).map
      fun v => (S.length - v) - bStar.offset
    let tailZeros := (b1 :: rest').map fun b => (b, blockZeroPositionsAux (pd P) b.offset b.len)
    let res := filterCandidates idx (pd P) bs tailZeros cands
    res.1.Nodup ∧
    (∀ i, i ∈ res.1 ↔ i ∈ stringOccurrences S P) ∧
    bStar.len ≤ P.length ∧
    res.2 ≤ P.length * (alphabetSize P + 7) + 1 := by
  have hspec_copy := hspec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpath, hdep, hpar, _, _, _, _, _,
    _, _, _, _, _, _, _, _⟩ := hspec
  set bs := b0 :: b1 :: rest'
  have hbs_dl_ne : bs.dropLast ≠ [] := by simp [bs]
  set bStar := minLenBlock bs.dropLast
  obtain ⟨hbStar_mem, hbStar_min⟩ := minLenBlock_spec bs.dropLast hbs_dl_ne
  have hbStar_in_bs : bStar ∈ bs := List.mem_of_mem_dropLast hbStar_mem
  obtain ⟨hbS_node, hbS_path, _⟩ := hblocks bStar hbStar_in_bs
  have hbS_bounds := blocksPartition_mem_bounds hpart bStar hbStar_in_bs
  have hbS_strict : bStar.offset + bStar.len < P.length := by
    have hlast_b := blocksPartition_mem_bounds hpart (bs.getLast (List.cons_ne_nil _ _))
      (List.getLast_mem (List.cons_ne_nil _ _))
    have h1 := dropLast_block_end_lt bs 0 hpart (List.cons_ne_nil _ _) bStar hbStar_mem
    omega
  have hd0 : idx.depth.getD 0 0 = 0 := by
    rw [hdep 0 (by omega), hpath 0 (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_cph]; omega), Option.getD_some, cph_zero]; rfl
  have hbS_N : bStar.nodeId < S.length + 1 := by rw [length_cph] at hbS_node; exact hbS_node
  have hbS_dep : idx.depth.getD bStar.nodeId 0 = bStar.len := by
    rw [hdep bStar.nodeId hbS_N, hpath bStar.nodeId hbS_N, hbS_path, length_pd,
      List.length_take, List.length_drop]
    omega
  have hancs_sp := collectNonRootAncs_spec hd0 hpar bStar.len bStar.nodeId hbS_N (by omega)
  dsimp only at hancs_sp
  set ancs := collectNonRootAncs idx.parent bStar.len bStar.nodeId
  obtain ⟨hancs_len, hancs_nd, hancs_mem, hancs_comp⟩ := hancs_sp
  set filtAncs := ancs.filter fun v =>
    decide (idx.mrp.getD v 0 = bStar.nodeId ∧
      bStar.offset ≤ S.length - v ∧ (S.length - v) - bStar.offset + P.length ≤ S.length)
  set cands := filtAncs.map fun v => (S.length - v) - bStar.offset
  have hcands_nd : cands.Nodup := by
    rw [List.nodup_map_iff_inj_on (hancs_nd.filter _)]
    intro v1 hv1 v2 hv2 heq
    obtain ⟨ha1, hf1⟩ := List.mem_filter.mp hv1
    obtain ⟨ha2, hf2⟩ := List.mem_filter.mp hv2
    rw [decide_eq_true_eq] at hf1 hf2
    have hb1 := hancs_mem v1 ha1; have hb2 := hancs_mem v2 ha2
    omega
  have hcands_len : cands.length ≤ bStar.len := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [hancs_len, hbS_dep])
  set tailBlocks := b1 :: rest'
  set tailZeros := tailBlocks.map fun b => (b, blockZeroPositionsAux (pd P) b.offset b.len)
  have htz_bound : ∀ p ∈ tailZeros, p.2.length ≤ alphabetSize P := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    have hb_in : b ∈ bs := List.mem_cons_of_mem b0 hb
    have hbb := blocksPartition_mem_bounds hpart b hb_in
    dsimp only
    rw [blockZeroPositionsAux_spec P b.offset b.len hbb.2.2]
    exact (length_zeroPositions_pd_le _).trans
      ((alphabetSize_take_le _ _).trans (alphabetSize_drop_le P b.offset))
  have hfc := filterCandidates_spec idx (pd P) bs tailZeros (alphabetSize P) htz_bound cands
  rcases hfc_eq : filterCandidates idx (pd P) bs tailZeros cands with ⟨matched, filtSt⟩
  rw [hfc_eq] at hfc
  dsimp only at hfc ⊢
  obtain ⟨hmatch_mem, hmatch_nd, hfilt_st⟩ := hfc
  have hmem_occ : ∀ i, i ∈ matched ↔ i ∈ stringOccurrences S P := by
    intro i
    rw [hmatch_mem i, mem_stringOccurrences_iff, ctMatch_iff_pd_eq]
    constructor
    · rintro ⟨hi_cand, hbl_ok, hzr_ok⟩
      rw [List.mem_map] at hi_cand
      obtain ⟨v, hv, rfl⟩ := hi_cand
      obtain ⟨_, hf⟩ := List.mem_filter.mp hv
      rw [decide_eq_true_eq] at hf
      exact ⟨hf.2.2, case_multi_sound hspec_copy hpart hblocks hf.2.2 hbl_ok hzr_ok⟩
    · rintro ⟨hi_le, hpd_eq⟩
      obtain ⟨⟨v, hv_anc, hmrp_id, hbo_le, hlen_le, hveq⟩, hbl_ok, hzr_ok⟩ :=
        case_multi_complete hspec_copy hpart hblocks hbStar_in_bs hbS_strict hancs_comp hi_le hpd_eq
      exact ⟨List.mem_map.mpr ⟨v, List.mem_filter.mpr
        ⟨hv_anc, decide_eq_true ⟨hmrp_id, hbo_le, hlen_le⟩⟩, hveq⟩, hbl_ok, hzr_ok⟩
  -- Complexity bound: `bStar.len * (k - 1) ≤ m`!
  have hbStar_mul_dl : bStar.len * bs.dropLast.length ≤ P.length := by
    have h1 := mul_length_le_sum_len bStar.len bs.dropLast hbStar_min
    have h2 : (bs.dropLast.map fun b => b.len).sum ≤ (bs.map fun b => b.len).sum := by
      have hsp : bs = bs.dropLast ++ [bs.getLast (List.cons_ne_nil _ _)] :=
        (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
      conv_rhs => rw [hsp]
      simp [List.map_append, List.sum_append]
    have h3 := (blocksPartition_sum_len hpart).2
    omega
  have hdl_eq : bs.dropLast.length = tailBlocks.length := by simp [bs, tailBlocks]
  have hbs_eq : bs.length = tailBlocks.length + 1 := by simp [bs, tailBlocks]
  have htz_len : tailZeros.length = tailBlocks.length := by simp [tailZeros]
  have hbS_le_m : bStar.len ≤ P.length := by omega
  have hfilt_bound : filtSt ≤ P.length * (alphabetSize P + 7) + 1 := by
    have hmul1 : cands.length * (bs.length + tailZeros.length * (alphabetSize P + 1) + 2) ≤
        bStar.len * (tailBlocks.length * (alphabetSize P + 2) + 3) := by
      rw [hbs_eq, htz_len]
      refine Nat.mul_le_mul hcands_len ?_
      have : tailBlocks.length + 1 + tailBlocks.length * (alphabetSize P + 1) + 2 =
          tailBlocks.length * (alphabetSize P + 2) + 3 := by
        simp only [Nat.mul_add]; omega
      omega
    have hmul2 : bStar.len * (tailBlocks.length * (alphabetSize P + 2) + 3) =
        (bStar.len * tailBlocks.length) * (alphabetSize P + 2) + 3 * bStar.len := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm bStar.len 3]
    have hmul3 : (bStar.len * tailBlocks.length) * (alphabetSize P + 2) ≤
        P.length * (alphabetSize P + 2) :=
      Nat.mul_le_mul_right _ (hdl_eq ▸ hbStar_mul_dl)
    have hmul4 : P.length * (alphabetSize P + 2) + 3 * P.length ≤
        P.length * (alphabetSize P + 7) := by
      rw [Nat.mul_comm 3 P.length, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  change (filterCandidates idx (pd P) bs tailZeros cands).1.Nodup ∧
    (∀ i, i ∈ (filterCandidates idx (pd P) bs tailZeros cands).1 ↔ i ∈ stringOccurrences S P) ∧
    bStar.len ≤ P.length ∧
    (filterCandidates idx (pd P) bs tailZeros cands).2 ≤ P.length * (alphabetSize P + 7) + 1
  rw [hfc_eq]
  exact ⟨hmatch_nd hcands_nd, hmem_occ, hbS_le_m, hfilt_bound⟩

/-- **Theorem 4 (`main.tex:1181-1188`)**:
Using the `O(n)`-space edge-sorted `CPH(S)` augmented with maximal reach pointers
(`idx := buildStringIndex S`), `matchString idx P` finds all `occ` Cartesian-tree occurrences of
any pattern `P` of length `m` in `S` (duplicate-free and exact) in
`O(m(σ_P + log(min{m, h})) + occ)` elementary steps, where `h = shtHeight (cph S)`. -/
theorem matchString_spec (S P : List α) {idx : StringCPHIndex}
    (hspec : StringCPHIndexSpec S idx) :
    let res := matchString idx P
    res.occurrences.Nodup ∧
    (∀ i, i ∈ res.occurrences ↔ i ∈ stringOccurrences S P) ∧
    idx.indexSpace = 10 * S.length + 9 ∧
    res.steps ≤
      P.length * (alphabetSize P + 2 * Nat.log 2 (min P.length (shtHeight (cph S)) + 1) + 21) +
        (stringOccurrences S P).length + 6 := by
  have hspec_copy := hspec
  have hstrLen : idx.strLen = S.length := hspec.1
  have hidxSpace : idx.indexSpace = 10 * S.length + 9 :=
    hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold matchString
  dsimp only
  rw [hstrLen]
  by_cases hm0 : P.length = 0
  · simp only [hm0, ↓reduceIte]
    have hPnil : P = [] := List.eq_nil_of_length_eq_zero hm0
    subst hPnil
    have hmem_all : ∀ i, i ∈ List.range (S.length + 1) ↔ i ∈ stringOccurrences S [] := by
      intro i
      rw [List.mem_range, mem_stringOccurrences_iff, ctMatch_iff_pd_eq]
      simp only [List.length_nil, Nat.add_zero, List.take_zero, pd_nil, and_true]
      omega
    have hlen_occ : S.length + 1 = (stringOccurrences S []).length := by
      have hset : (List.range (S.length + 1)).toFinset = (stringOccurrences S []).toFinset := by
        ext i; simp [hmem_all]
      have hc := congrArg Finset.card hset
      rw [List.toFinset_card_of_nodup List.nodup_range,
        List.toFinset_card_of_nodup (nodup_stringOccurrences S []), List.length_range] at hc
      exact hc
    refine ⟨List.nodup_range, hmem_all, hidxSpace, ?_⟩
    rw [hlen_occ]; simp
  · simp only [hm0, ↓reduceIte]
    by_cases hn0 : S.length = 0
    · simp only [hn0, ↓reduceIte]
      have hSnil : S = [] := List.eq_nil_of_length_eq_zero hn0
      subst hSnil
      refine ⟨List.nodup_nil, fun i => ?_, hidxSpace, by omega⟩
      rw [mem_stringOccurrences_iff]
      simp only [List.length_nil, Nat.le_zero, Nat.add_eq_zero_iff, List.not_mem_nil, false_iff,
        not_and]
      intro h; exact absurd h.2 hm0
    · simp only [hn0, ↓reduceIte]
      have hvt := stringCPHIndex_validCPHTree hspec_copy
      have h0mem : [0] ∈ cph S := zero_mem_cph_of_ne_nil (List.ne_nil_of_length_pos (by omega))
      have hfr := factorizePattern_spec P hvt h0mem
      rcases hfr_eq : factorizePattern P idx.edges idx.edgeStart with ⟨blocks, pdP, fSt, ok⟩
      rw [hfr_eq] at hfr
      dsimp only at hfr ⊢
      obtain ⟨_, hpdP, hpart, hblocks, hfSt⟩ := hfr
      cases blocks with
      | nil =>
        exfalso; rw [blocksPartition_nil_iff] at hpart; omega
      | cons b0 rest =>
        cases rest with
        | nil =>
          dsimp only
          obtain ⟨hb_node, hb_path, _⟩ := hblocks b0 List.mem_cons_self
          obtain ⟨hnd, hmem, hocc_ge⟩ :=
            matchString_case_one hspec_copy hm0 hn0 hpart hb_node hb_path
          refine ⟨hnd, hmem, hidxSpace, ?_⟩
          have h1 : P.length * (2 * Nat.log 2 (min P.length (shtHeight (cph S)) + 1) + 11) +
              P.length ≤
              P.length * (alphabetSize P +
                2 * Nat.log 2 (min P.length (shtHeight (cph S)) + 1) + 21) := by
            have hadd : P.length * (2 * Nat.log 2 (min P.length (shtHeight (cph S)) + 1) + 11) +
                P.length =
                P.length * (2 * Nat.log 2 (min P.length (shtHeight (cph S)) + 1) + 12) := by
              rw [← Nat.mul_succ]
            rw [hadd]
            exact Nat.mul_le_mul_left _ (by omega)
          omega
        | cons b1 rest' =>
          dsimp only
          subst hpdP
          have hmc := matchString_case_multi hspec_copy hpart hblocks
          dsimp only at hmc
          obtain ⟨hnd, hmem, hbS_le, hfilt_le⟩ := hmc
          have htot :
              P.length * (2 * Nat.log 2 (min P.length (shtHeight (cph S)) + 1) + 11) +
                P.length + P.length + P.length * (alphabetSize P + 7) ≤
              P.length * (alphabetSize P +
                2 * Nat.log 2 (min P.length (shtHeight (cph S)) + 1) + 21) := by
            calc P.length * (2 * Nat.log 2 (min P.length (shtHeight (cph S)) + 1) + 11) +
                  P.length + P.length + P.length * (alphabetSize P + 7)
                = P.length * (alphabetSize P +
                    2 * Nat.log 2 (min P.length (shtHeight (cph S)) + 1) + 20) := by
                  simp only [Nat.mul_add]; omega
              _ ≤ P.length * (alphabetSize P +
                    2 * Nat.log 2 (min P.length (shtHeight (cph S)) + 1) + 21) :=
                  Nat.mul_le_mul_left _ (by omega)
          refine ⟨hnd, hmem, hidxSpace, ?_⟩
          omega

end StringPatternMatching

end

end Papers.arxiv_2106_01595
