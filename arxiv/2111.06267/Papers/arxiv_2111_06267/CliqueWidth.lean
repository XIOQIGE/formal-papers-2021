module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.CliqueWidthCheckEqs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Section 6 (Algorithm): Polynomial-Time DP on Bounded Clique-Width (`Theorem 6`)

This module completes Section 6 (`main.tex:1537–1631`) of Gaikwad & Maity, *The Harmless Set
Problem*, combining the irredundancy/threshold validator (`CliqueWidthCheck.lean`) and the
repaired `CwValidTuple` recurrences (`CliqueWidthDP.lean`) into a full multi-tape Turing-machine
polynomial-time decision algorithm for `CwHarmlessSet c`:

* Shifted-`ℕ` state representation `(r, s)` (`encodeOptZ`), deduplicated via `nubStates` to bound
  each DP table by `((n + 1) * (2 * n + 3)) ^ c` states for fixed clique-width bound `c`.
* Stack-based bottom-up DP fold (`cwDpStep`) over `cwPostorder x.expr`, proved 1:1 equivalent to
  `HasHarmlessSet x.expr.graph x.thresholdOf x.k` on all irredundant, valid instances.
* **Theorem 6** (`cliqueth`, `main.tex:1537–1539`): `CwHarmlessSet c ∈ P (encCwHarmlessSet c)`,
  proved unconditionally under standard Lean axioms, together with a non-vacuity witness
  `cwHarmlessSet_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph Turing.MultiTapeTM Cslib.Complexity

/-! ### Part 1: Shifted-`ℕ` DP States and Table Operations -/

section CwDPAlgorithm

/-- One DP state `(r, s)` with length-`c` unary lists (`s[i] = 0` encodes `∞ = none`, and
`s[i] = z + n + 1 ≥ 1` encodes `some z`). -/
abbrev CwDPState := List ℕ × List ℕ
/-- A list of encoded clique-width DP states representing one DP table. -/
abbrev CwDPTable := List CwDPState
/-- Bottom-up evaluation accumulator `(offset, stack)` for clique-width DP execution. -/
abbrev CwDPAcc := ℕ × List CwDPTable
private def encCwDPState : CwDPState ↪ List Bool :=
  encPair (encList encUnary) (encList encUnary)
private def encCwDPTable : CwDPTable ↪ List Bool :=
  encList encCwDPState
private def encCwDPAcc : CwDPAcc ↪ List Bool :=
  encPair encUnary (encList encCwDPTable)

/-- Encode `Option ℤ` relative to `n : ℕ`: `none ↦ 0`, `some z ↦ (z + n + 1).toNat`. -/
@[expose] def encodeOptZ (n : ℕ) : Option ℤ → ℕ
  | none => 0
  | some z => (z + (n + 1 : ℤ)).toNat

/-- Shifted-`ℕ` minimum preserving `0 = none`. -/
@[expose] def optMinNat (a b : ℕ) : ℕ :=
  if a == 0 then b else if b == 0 then a else min a b

/-- Shifted-`ℕ` subtraction preserving `0 = none`. -/
@[expose] def optSubNat (a r : ℕ) : ℕ :=
  if a == 0 then 0 else a - r

/-- Deduplicate a DP table in quadratic time, preserving list membership. -/
@[expose] def nubStates (l : CwDPTable) : CwDPTable :=
  l.foldl (fun acc st => if acc.any fun a => a == st then acc else acc ++ [st]) []

/-- Base DP table for `.empty`: a single zero state. -/
@[expose] def dpStepEmpty (c : ℕ) : CwDPTable :=
  [(List.replicate c 0, List.replicate c 0)]

/-- Leaf DP table for `.vertex l` with clamped vertex threshold `tv`. -/
@[expose] def dpStepVertex (c n l tv : ℕ) : CwDPTable :=
  if (n == 0) || (c ≤ l) then []
  else
    let s := (List.range c).map fun i => if i == l then tv + n + 1 else 0
    let r0 := List.replicate c 0
    let r1 := (List.range c).map fun i => if i == l then 1 else 0
    [(r0, s), (r1, s)]

/-- Single pair combination for `.union`. -/
@[expose] def dpUnionPair (c n : ℕ) (p₁ p₂ : CwDPState) : CwDPState :=
  let r := (List.range c).map fun i => min (p₁.1.getD i 0 + p₂.1.getD i 0) n
  let s := (List.range c).map fun i => optMinNat (p₁.2.getD i 0) (p₂.2.getD i 0)
  (r, s)

/-- DP table transition for `.union`. -/
@[expose] def dpStepUnion (c n : ℕ) (t₁ t₂ : CwDPTable) : CwDPTable :=
  nubStates (t₁.flatMap fun p₁ => t₂.map fun p₂ => dpUnionPair c n p₁ p₂)

/-- Single state map for `.join src dst`. -/
@[expose] def dpJoinState (c src dst : ℕ) (p : CwDPState) : CwDPState :=
  let rsrc := p.1.getD src 0
  let rdst := p.1.getD dst 0
  let s := (List.range c).map fun i =>
    if i == src then optSubNat (p.2.getD i 0) rdst
    else if i == dst then optSubNat (p.2.getD i 0) rsrc
    else p.2.getD i 0
  (p.1, s)

/-- DP table transition for `.join src dst`. -/
@[expose] def dpStepJoin (c src dst : ℕ) (t : CwDPTable) : CwDPTable :=
  nubStates (t.map (dpJoinState c src dst))

/-- Single state map for `.relabel src dst`. -/
@[expose] def dpRelabelState (c n src dst : ℕ) (p : CwDPState) : CwDPState :=
  let rsrc := p.1.getD src 0
  let rdst := p.1.getD dst 0
  let ssrc := p.2.getD src 0
  let sdst := p.2.getD dst 0
  let r := (List.range c).map fun i =>
    if i == src then 0
    else if i == dst then min (rsrc + rdst) n
    else p.1.getD i 0
  let s := (List.range c).map fun i =>
    if i == src then 0
    else if i == dst then optMinNat ssrc sdst
    else p.2.getD i 0
  (r, s)

/-- DP table transition for `.relabel src dst`. -/
@[expose] def dpStepRelabel (c n src dst : ℕ) (t : CwDPTable) : CwDPTable :=
  nubStates (t.map (dpRelabelState c n src dst))

/-- Stack-based DP fold step driven by decoded token triple `(kind, a, b)` and captured
parameter `(n, tCaps)`. -/
@[expose] def cwDpStepCode (c : ℕ) (par : ℕ × List ℕ) (acc : CwDPAcc)
    (code : ℕ × ℕ × ℕ) : CwDPAcc :=
  let n := par.1
  let tCaps := par.2
  let idx := acc.1
  let stk := acc.2
  if code.1 == 0 then (idx, dpStepEmpty c :: stk)
  else if code.1 == 1 then
    (idx + 1, dpStepVertex c n code.2.1 (tCaps.getD idx 0) :: stk)
  else if code.1 == 2 then
    let t₂ := stk.headD []
    let t₁ := stk.tail.headD []
    (idx, dpStepUnion c n t₁ t₂ :: stk.tail.tail)
  else if code.1 == 3 then
    (idx, dpStepJoin c code.2.1 code.2.2 (stk.headD []) :: stk.tail)
  else
    (idx, dpStepRelabel c n code.2.1 code.2.2 (stk.headD []) :: stk.tail)

/-- Stack-based DP fold step on a `CwTok c` instruction. -/
@[expose] def cwDpStep (c : ℕ) (par : ℕ × List ℕ) (acc : CwDPAcc) (tok : CwTok c) : CwDPAcc :=
  cwDpStepCode c par acc (cwTokCode tok)

/-- Sum of a unary list computed by `foldl (· + ·) 0`. -/
@[expose] def unaryListSum (l : List ℕ) : ℕ :=
  l.foldl (· + ·) 0

/-- Full polynomial-time decision procedure for `CwHarmlessSet c`. -/
@[expose] def decideCwHarmless (c : ℕ) (x : CwHarmlessSetInstance c) : Bool :=
  let n := x.thresholds.length
  let tCaps := x.thresholds.map fun tv => min (n + 1) tv
  let res := (cwPostorder x.expr).foldl (cwDpStep c (n, tCaps)) (0, [])
  let tbl := res.2.headD []
  let kCap := min (n + 1) x.k
  checkCwIrredAndThresholds x &&
    tbl.any fun p =>
      decide (kCap ≤ unaryListSum p.1) && p.2.all fun b => (b == 0) || decide (n + 2 ≤ b)

end CwDPAlgorithm

/-! ### Part 2: Exactness of the Shifted-`ℕ` Representation & DP Fold -/

section CwDPExactness

private lemma getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private lemma unaryListSum_eq_sum (l : List ℕ) : unaryListSum l = l.sum := by
  unfold unaryListSum
  have hgen : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (· + ·) acc = acc + xs.sum := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons y ys ih => intro acc; simp [List.foldl_cons, ih, List.sum_cons, Nat.add_assoc]
  simpa using hgen l 0

private lemma sum_eq_fin_sum {c : ℕ} :
    ∀ (l : List ℕ), l.length = c → l.sum = ∑ i : Fin c, l.getD i.val 0 := by
  induction c with
  | zero =>
    intro l hl
    rw [List.length_eq_zero_iff.mp hl]
    simp
  | succ c ih =>
    intro l hl
    rcases l with _ | ⟨a, t⟩
    · simp at hl
    · simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [List.sum_cons, ih t hl, Fin.sum_univ_succ]
      rfl

private lemma mem_nubStates {l : CwDPTable} {st : CwDPState} : st ∈ nubStates l ↔ st ∈ l := by
  unfold nubStates
  have hgen : ∀ (xs acc : CwDPTable),
      st ∈ xs.foldl (fun a x => if a.any fun b => b == x then a else a ++ [x]) acc ↔
        st ∈ acc ∨ st ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      split_ifs with hmem
      · rw [ih]
        simp only [List.any_eq_true, beq_iff_eq] at hmem
        obtain ⟨b, hb, rfl⟩ := hmem
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hb
          · exact Or.inr h
      · rw [ih]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ((h | rfl) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr h
  simpa using hgen l []

private lemma nodup_nubStates (l : CwDPTable) : (nubStates l).Nodup := by
  unfold nubStates
  have hgen : ∀ (xs acc : CwDPTable), acc.Nodup →
      (xs.foldl (fun a x => if a.any fun b => b == x then a else a ++ [x]) acc).Nodup := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons y ys ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      split_ifs with hmem
      · exact ih acc hacc
      · refine ih _ (List.nodup_append.mpr ⟨hacc, List.nodup_singleton y, fun a ha b hb => ?_⟩)
        simp only [List.mem_singleton] at hb
        subst hb; intro heq; subst heq
        exact hmem (List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true a⟩)
  exact hgen l [] List.nodup_nil

private def OptGeNegN (n : ℕ) : Option ℤ → Prop
  | none => True
  | some z => -(n : ℤ) ≤ z

private lemma encodeOptZ_pos {n : ℕ} {z : ℤ} (hz : -(n : ℤ) ≤ z) :
    1 ≤ encodeOptZ n (some z) ∧ (encodeOptZ n (some z) : ℤ) = z + (n + 1 : ℤ) := by
  dsimp only [encodeOptZ]
  have h1 : (1 : ℤ) ≤ z + (n + 1 : ℤ) := by omega
  have h2 : ((z + (n + 1 : ℤ)).toNat : ℤ) = z + (n + 1 : ℤ) := Int.toNat_of_nonneg (by omega)
  exact ⟨by omega, h2⟩

private lemma optMinNat_encodeOptZ {n : ℕ} {a b : Option ℤ}
    (ha : OptGeNegN n a) (hb : OptGeNegN n b) :
    optMinNat (encodeOptZ n a) (encodeOptZ n b) = encodeOptZ n (optMin a b) := by
  cases a with
  | none => cases b <;> simp [optMinNat, encodeOptZ, optMin_none_left]
  | some za =>
    have hpa := encodeOptZ_pos ha
    have hza : encodeOptZ n (some za) ≠ 0 := by omega
    cases b with
    | none =>
      simp only [optMinNat, beq_false_of_ne hza, Bool.false_eq_true, ↓reduceIte, optMin_none_right]
      rfl
    | some zb =>
      have hpb := encodeOptZ_pos hb
      have hzb : encodeOptZ n (some zb) ≠ 0 := by omega
      simp only [optMinNat, beq_false_of_ne hza, beq_false_of_ne hzb, Bool.false_eq_true,
        ↓reduceIte, optMin_some_some]
      have hpm := encodeOptZ_pos (show OptGeNegN n (some (min za zb)) by
        unfold OptGeNegN at ha hb ⊢; exact le_min ha hb)
      dsimp only [encodeOptZ] at hpa hpb hpm ⊢
      omega

private lemma optSubNat_encodeOptZ {n r : ℕ} {a : Option ℤ}
    (ha : OptGeNegN n a) (hsub : OptGeNegN n (optSub a r)) :
    optSubNat (encodeOptZ n a) r = encodeOptZ n (optSub a r) := by
  cases a with
  | none => simp [optSubNat, encodeOptZ, optSub_none]
  | some za =>
    have hpa := encodeOptZ_pos ha
    have hza : encodeOptZ n (some za) ≠ 0 := by omega
    simp only [optSubNat, beq_false_of_ne hza, Bool.false_eq_true, ↓reduceIte, optSub_some]
    have hps := encodeOptZ_pos hsub
    dsimp only [encodeOptZ] at hpa hps ⊢
    omega

private lemma optGeOne_iff_encodeOptZ {n : ℕ} {a : Option ℤ} (ha : OptGeNegN n a) :
    optGeOne a ↔ encodeOptZ n a = 0 ∨ n + 2 ≤ encodeOptZ n a := by
  cases a with
  | none => simp [optGeOne_none, encodeOptZ]
  | some z =>
    have hp := encodeOptZ_pos ha
    have hne : encodeOptZ n (some z) ≠ 0 := by omega
    simp only [optGeOne_some, hne, false_or]
    omega

private lemma cwValidTuple_bounds {c n : ℕ} {e : CwExpr c} {t : e.Vertex → ℕ}
    {r : Fin c → ℕ} {s : Fin c → Option ℤ}
    (hn : Fintype.card e.Vertex ≤ n) (hval : CwValidTuple e t r s) (i : Fin c) :
    r i ≤ n ∧ OptGeNegN n (s i) := by
  obtain ⟨S, hr, hs⟩ := hval
  refine ⟨?_, ?_⟩
  · rw [hr i]
    exact ((Finset.card_filter_le S _).trans (Finset.card_le_univ S)).trans hn
  · have hsi := hs i
    cases hval_i : s i with
    | none => trivial
    | some z =>
      rw [hval_i] at hsi
      obtain ⟨v, _, hz⟩ := hsi.2
      have hdeg : degIn e.graph S v ≤ n := by
        rw [degIn_eq_card_filter]
        exact ((Finset.card_filter_le S _).trans (Finset.card_le_univ S)).trans hn
      unfold OptGeNegN; omega

private def DPStateMatches {c : ℕ} (n : ℕ) (r : Fin c → ℕ) (s : Fin c → Option ℤ)
    (p : CwDPState) : Prop :=
  p.1.length = c ∧ p.2.length = c ∧
    ∀ i : Fin c, p.1.getD i.val 0 = r i ∧ p.2.getD i.val 0 = encodeOptZ n (s i)

private def DPStateValid {c : ℕ} (n : ℕ) (e : CwExpr c) (t : e.Vertex → ℕ) (p : CwDPState) : Prop :=
  ∃ r s, CwValidTuple e t r s ∧ DPStateMatches n r s p

private def dpVec {c : ℕ} (n : ℕ) (r : Fin c → ℕ) (s : Fin c → Option ℤ) : CwDPState :=
  ((List.finRange c).map r, (List.finRange c).map fun i => encodeOptZ n (s i))

private lemma dpStateMatches_dpVec {c : ℕ} (n : ℕ) (r : Fin c → ℕ) (s : Fin c → Option ℤ) :
    DPStateMatches n r s (dpVec n r s) := by
  refine ⟨by simp [dpVec], by simp [dpVec], fun i => ⟨?_, ?_⟩⟩
  · rw [getD_eq_getElem _ _ (by simp [dpVec, i.isLt])]; simp [dpVec]
  · rw [getD_eq_getElem _ _ (by simp [dpVec, i.isLt])]; simp [dpVec]

private def tAt {c : ℕ} (e : CwExpr c) (offset : ℕ) (tCaps : List ℕ) (v : e.Vertex) : ℕ :=
  tCaps.getD (offset + cwVertexIdx e v) 0

private lemma dpTableCorrect_empty {c n : ℕ} (t : (CwExpr.empty : CwExpr c).Vertex → ℕ)
    (p : CwDPState) :
    p ∈ dpStepEmpty c ↔ DPStateValid n (.empty : CwExpr c) t p := by
  simp only [dpStepEmpty, List.mem_singleton]
  constructor
  · rintro rfl
    refine ⟨fun _ => 0, fun _ => none, (cwValidTuple_empty t _ _).mpr fun _ => ⟨rfl, rfl⟩,
      List.length_replicate, List.length_replicate, fun i => ?_⟩
    rw [getD_eq_getElem _ _ (by simp [i.isLt])]
    simp [encodeOptZ]
  · rintro ⟨r, s, hval, hm⟩
    have hrs := (cwValidTuple_empty t r s).mp hval
    refine Prod.ext ?_ ?_ <;> refine List.ext_getElem (by simp [hm.1, hm.2.1]) fun i hi1 hi2 => ?_
    · rw [List.length_replicate] at hi2
      have h1 := (hm.2.2 ⟨i, hi2⟩).1
      rw [getD_eq_getElem _ _ hi1, (hrs ⟨i, hi2⟩).1] at h1
      simp [h1]
    · rw [List.length_replicate] at hi2
      have h2 := (hm.2.2 ⟨i, hi2⟩).2
      rw [getD_eq_getElem _ _ hi1, (hrs ⟨i, hi2⟩).2] at h2
      simp [encodeOptZ, h2]

private lemma dpTableCorrect_vertex {c n : ℕ} (hn : 1 ≤ n) (l : Fin c)
    (t : (CwExpr.vertex l).Vertex → ℕ) (p : CwDPState) :
    p ∈ dpStepVertex c n l.val (t ()) ↔ DPStateValid n (.vertex l) t p := by
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  have hcl : decide (c ≤ l.val) = false := decide_eq_false (Nat.not_le_of_lt l.isLt)
  unfold dpStepVertex
  split_ifs with hbad
  · simp [hn0, hcl] at hbad
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  let sFn : Fin c → Option ℤ := fun i => if i = l then some (t () : ℤ) else none
  have henc_s : ∀ i : Fin c,
      ((List.range c).map fun j => if j == l.val then t () + n + 1 else 0).getD i.val 0 =
        encodeOptZ n (sFn i) := by
    intro i
    rw [getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
    by_cases hil : i = l
    · rw [hil]; simp [sFn, encodeOptZ]; omega
    · simp [sFn, hil, beq_false_of_ne (Fin.val_ne_of_ne hil), encodeOptZ]
  constructor
  · rintro (rfl | rfl)
    · refine ⟨fun _ => 0, sFn, (cwValidTuple_vertex l t _ _).mpr
        ⟨fun j hj => ⟨rfl, ite_eq_right_iff.mpr fun h => (hj h).elim⟩,
          Or.inl rfl, by simp [sFn]⟩,
        List.length_replicate, by simp, fun i => ⟨?_, henc_s i⟩⟩
      rw [getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_replicate]
    · refine ⟨fun i => if i = l then 1 else 0, sFn, (cwValidTuple_vertex l t _ _).mpr
        ⟨fun j hj => ⟨ite_eq_right_iff.mpr fun h => (hj h).elim,
            ite_eq_right_iff.mpr fun h => (hj h).elim⟩,
          Or.inr (by simp), by simp [sFn]⟩,
        by simp, by simp, fun i => ⟨?_, henc_s i⟩⟩
      rw [getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
      by_cases hil : i = l
      · rw [hil]; simp
      · simp [hil, beq_false_of_ne (Fin.val_ne_of_ne hil)]
  · rintro ⟨r, s, hval, hm⟩
    obtain ⟨hoth, hrl, hsl⟩ := (cwValidTuple_vertex l t r s).mp hval
    have hs_eq : ∀ i : Fin c, encodeOptZ n (s i) = encodeOptZ n (sFn i) := fun i => by
      by_cases hil : i = l
      · rw [hil, hsl]; simp [sFn]
      · rw [(hoth i hil).2]; simp [sFn, hil]
    have hmatch_s : p.2 = (List.range c).map fun i => if i == l.val then t () + n + 1 else 0 := by
      refine List.ext_getElem (by simp [hm.2.1]) fun i hi1 hi2 => ?_
      rw [List.length_map, List.length_range] at hi2
      have h2 := (hm.2.2 ⟨i, hi2⟩).2
      rw [getD_eq_getElem _ _ hi1, hs_eq ⟨i, hi2⟩, ← henc_s ⟨i, hi2⟩,
        getD_eq_getElem _ _ (by simp [hi2])] at h2
      exact h2
    rcases hrl with hl0 | hl1
    · left; refine Prod.ext ?_ hmatch_s
      refine List.ext_getElem (by simp [hm.1]) fun i hi1 hi2 => ?_
      rw [List.length_replicate] at hi2
      have h1 := (hm.2.2 ⟨i, hi2⟩).1; dsimp only at h1
      rw [getD_eq_getElem _ _ hi1] at h1
      have hri : r ⟨i, hi2⟩ = 0 := by
        by_cases hil : (⟨i, hi2⟩ : Fin c) = l
        · rw [hil, hl0]
        · exact (hoth ⟨i, hi2⟩ hil).1
      simp [h1, hri]
    · right; refine Prod.ext ?_ hmatch_s
      refine List.ext_getElem (by simp [hm.1]) fun i hi1 hi2 => ?_
      rw [List.length_map, List.length_range] at hi2
      have h1 := (hm.2.2 ⟨i, hi2⟩).1; dsimp only at h1
      rw [getD_eq_getElem _ _ hi1] at h1
      rw [List.getElem_map, List.getElem_range]
      by_cases hil : (⟨i, hi2⟩ : Fin c) = l
      · have hbeq : (i == l.val) = true := beq_iff_eq.mpr (congrArg Fin.val hil)
        rw [hil, hl1] at h1; simp only [hbeq, ↓reduceIte, h1]
      · rw [(hoth ⟨i, hi2⟩ hil).1] at h1
        simp [beq_false_of_ne (fun he => hil (Fin.ext he)), h1]

private lemma dpTableCorrect_union {c n : ℕ} {e₁ e₂ : CwExpr c}
    {t : (CwExpr.union e₁ e₂).Vertex → ℕ} {tbl₁ tbl₂ : CwDPTable}
    (hn : Fintype.card (CwExpr.union e₁ e₂).Vertex ≤ n)
    (ih₁ : ∀ p, p ∈ tbl₁ ↔ DPStateValid n e₁ (fun x => t (.inl x)) p)
    (ih₂ : ∀ p, p ∈ tbl₂ ↔ DPStateValid n e₂ (fun y => t (.inr y)) p)
    (p : CwDPState) :
    p ∈ dpStepUnion c n tbl₁ tbl₂ ↔ DPStateValid n (.union e₁ e₂) t p := by
  have hn1 : Fintype.card e₁.Vertex ≤ n := by
    rw [card_cwExprVertex_eq_cwVertexCount] at hn ⊢; rw [cwVertexCount_union] at hn; omega
  have hn2 : Fintype.card e₂.Vertex ≤ n := by
    rw [card_cwExprVertex_eq_cwVertexCount] at hn ⊢; rw [cwVertexCount_union] at hn; omega
  simp only [dpStepUnion, mem_nubStates, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    obtain ⟨r₁, s₁, hv1, hm1⟩ := (ih₁ p₁).mp hp₁
    obtain ⟨r₂, s₂, hv2, hm2⟩ := (ih₂ p₂).mp hp₂
    let r := fun i => r₁ i + r₂ i
    let s := fun i => optMin (s₁ i) (s₂ i)
    have hval : CwValidTuple (.union e₁ e₂) t r s :=
      cwValidTuple_union.mpr ⟨r₁, r₂, s₁, s₂, hv1, hv2, fun _ => rfl, fun _ => rfl⟩
    refine ⟨r, s, hval, by simp [dpUnionPair], by simp [dpUnionPair], fun i => ⟨?_, ?_⟩⟩
    · have hb := (cwValidTuple_bounds hn hval i).1
      rw [getD_eq_getElem _ _ (by simp [dpUnionPair, i.isLt])]
      simp only [dpUnionPair, List.getElem_map, List.getElem_range]
      rw [(hm1.2.2 i).1, (hm2.2.2 i).1]; exact min_eq_left hb
    · have hb1 := (cwValidTuple_bounds hn1 hv1 i).2
      have hb2 := (cwValidTuple_bounds hn2 hv2 i).2
      rw [getD_eq_getElem _ _ (by simp [dpUnionPair, i.isLt])]
      simp only [dpUnionPair, List.getElem_map, List.getElem_range]
      rw [(hm1.2.2 i).2, (hm2.2.2 i).2]; exact optMinNat_encodeOptZ hb1 hb2
  · rintro ⟨r, s, hval, hm⟩
    obtain ⟨r₁, r₂, s₁, s₂, hv1, hv2, hr, hs⟩ := cwValidTuple_union.mp hval
    refine ⟨dpVec n r₁ s₁, (ih₁ _).mpr ⟨r₁, s₁, hv1, dpStateMatches_dpVec n r₁ s₁⟩,
      dpVec n r₂ s₂, (ih₂ _).mpr ⟨r₂, s₂, hv2, dpStateMatches_dpVec n r₂ s₂⟩, ?_⟩
    have hm1 := dpStateMatches_dpVec n r₁ s₁; have hm2 := dpStateMatches_dpVec n r₂ s₂
    refine Prod.ext ?_ ?_ <;>
      refine List.ext_getElem (by simp [dpUnionPair, hm.1, hm.2.1]) fun i hi1 hi2 => ?_
    · unfold dpUnionPair at hi1 ⊢; rw [List.length_map, List.length_range] at hi1
      have hb := (cwValidTuple_bounds hn hval ⟨i, hi1⟩).1
      have hm_i := (hm.2.2 ⟨i, hi1⟩).1; dsimp only at hm_i; rw [getD_eq_getElem _ _ hi2] at hm_i
      simp only [List.getElem_map, List.getElem_range]
      rw [(hm1.2.2 ⟨i, hi1⟩).1, (hm2.2.2 ⟨i, hi1⟩).1, ← hr ⟨i, hi1⟩, min_eq_left hb, hm_i]
    · unfold dpUnionPair at hi1 ⊢; rw [List.length_map, List.length_range] at hi1
      have hb1 := (cwValidTuple_bounds hn1 hv1 ⟨i, hi1⟩).2
      have hb2 := (cwValidTuple_bounds hn2 hv2 ⟨i, hi1⟩).2
      have hm_i := (hm.2.2 ⟨i, hi1⟩).2; dsimp only at hm_i; rw [getD_eq_getElem _ _ hi2] at hm_i
      simp only [List.getElem_map, List.getElem_range]
      rw [(hm1.2.2 ⟨i, hi1⟩).2, (hm2.2.2 ⟨i, hi1⟩).2, optMinNat_encodeOptZ hb1 hb2,
        ← hs ⟨i, hi1⟩, hm_i]

private lemma dpTableCorrect_relabel {c n : ℕ} {src dst : Fin c} {hne : src ≠ dst}
    {e : CwExpr c} {t : (CwExpr.relabel src dst hne e).Vertex → ℕ} {tbl : CwDPTable}
    (hn : Fintype.card (CwExpr.relabel src dst hne e).Vertex ≤ n)
    (ih : ∀ p, p ∈ tbl ↔ DPStateValid n e t p) (p : CwDPState) :
    p ∈ dpStepRelabel c n src.val dst.val tbl ↔ DPStateValid n (.relabel src dst hne e) t p := by
  have hne_c : Fintype.card e.Vertex ≤ n := hn
  simp only [dpStepRelabel, mem_nubStates, List.mem_map]
  constructor
  · rintro ⟨p', hp', rfl⟩
    obtain ⟨r', s', hv', hm'⟩ := (ih p').mp hp'
    let r : Fin c → ℕ := fun i => if i = src then 0 else if i = dst then r' src + r' dst else r' i
    let s : Fin c → Option ℤ := fun i =>
      if i = src then none else if i = dst then optMin (s' src) (s' dst) else s' i
    have hval : CwValidTuple (.relabel src dst hne e) t r s :=
      cwValidTuple_relabel.mpr ⟨r', s', hv', by simp [r], by simp [r, hne.symm],
        fun _ hs hd => by simp [r, hs, hd], by simp [s], by simp [s, hne.symm],
        fun _ hs hd => by simp [s, hs, hd]⟩
    refine ⟨r, s, hval, by simp [dpRelabelState], by simp [dpRelabelState], fun i => ⟨?_, ?_⟩⟩
    · rw [getD_eq_getElem _ _ (by simp [dpRelabelState, i.isLt])]
      simp only [dpRelabelState, List.getElem_map, List.getElem_range]
      by_cases his : i = src
      · rw [his]; simp [r]
      · have hne_s : (i.val == src.val) = false := beq_false_of_ne (Fin.val_ne_of_ne his)
        by_cases hid : i = dst
        · have hdst_b := (cwValidTuple_bounds hn hval dst).1
          dsimp only [r] at hdst_b; simp only [hne.symm, ↓reduceIte] at hdst_b
          rw [hid, (hm'.2.2 src).1, (hm'.2.2 dst).1]
          simp only [beq_false_of_ne (Fin.val_ne_of_ne hne.symm),
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, r, hne.symm]
          exact min_eq_left hdst_b
        · rw [(hm'.2.2 i).1]; simp [hne_s, beq_false_of_ne (Fin.val_ne_of_ne hid), r, his, hid]
    · rw [getD_eq_getElem _ _ (by simp [dpRelabelState, i.isLt])]
      simp only [dpRelabelState, List.getElem_map, List.getElem_range]
      by_cases his : i = src
      · rw [his]; simp [s, encodeOptZ]
      · have hne_s : (i.val == src.val) = false := beq_false_of_ne (Fin.val_ne_of_ne his)
        by_cases hid : i = dst
        · have h1 := (cwValidTuple_bounds hne_c hv' src).2
          have h2 := (cwValidTuple_bounds hne_c hv' dst).2
          rw [hid, (hm'.2.2 src).2, (hm'.2.2 dst).2]
          simp only [beq_false_of_ne (Fin.val_ne_of_ne hne.symm), Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, s, hne.symm]
          exact optMinNat_encodeOptZ h1 h2
        · rw [(hm'.2.2 i).2]; simp [hne_s, beq_false_of_ne (Fin.val_ne_of_ne hid), s, his, hid]
  · rintro ⟨r, s, hval, hm⟩
    obtain ⟨r', s', hv', hrs, hrd, hro, hss, hsd, hso⟩ := cwValidTuple_relabel.mp hval
    have hm' := dpStateMatches_dpVec n r' s'
    refine ⟨dpVec n r' s', (ih _).mpr ⟨r', s', hv', hm'⟩, ?_⟩
    refine Prod.ext ?_ ?_ <;>
      refine List.ext_getElem (by simp [dpRelabelState, hm.1, hm.2.1]) fun i hi1 hi2 => ?_
    · unfold dpRelabelState at hi1 ⊢; rw [List.length_map, List.length_range] at hi1
      have hm_i := (hm.2.2 ⟨i, hi1⟩).1; dsimp only at hm_i; rw [getD_eq_getElem _ _ hi2] at hm_i
      simp only [List.getElem_map, List.getElem_range]
      by_cases his : (⟨i, hi1⟩ : Fin c) = src
      · have hbeq_s : (i == src.val) = true := beq_iff_eq.mpr (congrArg Fin.val his)
        simp only [hbeq_s, ↓reduceIte]; rw [hm_i, his, hrs]
      · have hne_s : (i == src.val) = false := beq_false_of_ne fun he => his (Fin.ext he)
        by_cases hid : (⟨i, hi1⟩ : Fin c) = dst
        · have hdst_b := (cwValidTuple_bounds hn hval dst).1
          have hbeq_d : (i == dst.val) = true := beq_iff_eq.mpr (congrArg Fin.val hid)
          simp only [hne_s, Bool.false_eq_true, ↓reduceIte, hbeq_d]
          rw [(hm'.2.2 src).1, (hm'.2.2 dst).1, ← hrd, min_eq_left hdst_b, ← hid, hm_i]
        · rw [(hm'.2.2 ⟨i, hi1⟩).1]
          simp only [hne_s, beq_false_of_ne fun he => hid (Fin.ext he),
            Bool.false_eq_true, ↓reduceIte]
          rw [← hro ⟨i, hi1⟩ his hid, hm_i]
    · unfold dpRelabelState at hi1 ⊢; rw [List.length_map, List.length_range] at hi1
      have hm_i := (hm.2.2 ⟨i, hi1⟩).2; dsimp only at hm_i; rw [getD_eq_getElem _ _ hi2] at hm_i
      simp only [List.getElem_map, List.getElem_range]
      by_cases his : (⟨i, hi1⟩ : Fin c) = src
      · have hbeq_s : (i == src.val) = true := beq_iff_eq.mpr (congrArg Fin.val his)
        simp only [hbeq_s, ↓reduceIte]; rw [hm_i, his, hss]; simp [encodeOptZ]
      · have hne_s : (i == src.val) = false := beq_false_of_ne fun he => his (Fin.ext he)
        by_cases hid : (⟨i, hi1⟩ : Fin c) = dst
        · have h1 := (cwValidTuple_bounds hne_c hv' src).2
          have h2 := (cwValidTuple_bounds hne_c hv' dst).2
          have hbeq_d : (i == dst.val) = true := beq_iff_eq.mpr (congrArg Fin.val hid)
          simp only [hne_s, Bool.false_eq_true, ↓reduceIte, hbeq_d]
          rw [(hm'.2.2 src).2, (hm'.2.2 dst).2, optMinNat_encodeOptZ h1 h2, ← hsd, ← hid, hm_i]
        · rw [(hm'.2.2 ⟨i, hi1⟩).2]
          simp only [hne_s, beq_false_of_ne fun he => hid (Fin.ext he),
            Bool.false_eq_true, ↓reduceIte]
          rw [← hso ⟨i, hi1⟩ his hid, hm_i]

private lemma dpTableCorrect_join {c n : ℕ} {src dst : Fin c} {hne : src ≠ dst}
    {e : CwExpr c} (hirr : CwIrredundant (.join src dst hne e))
    {t : (CwExpr.join src dst hne e).Vertex → ℕ} {tbl : CwDPTable}
    (hn : Fintype.card (CwExpr.join src dst hne e).Vertex ≤ n)
    (ih : ∀ p, p ∈ tbl ↔ DPStateValid n e t p) (p : CwDPState) :
    p ∈ dpStepJoin c src.val dst.val tbl ↔ DPStateValid n (.join src dst hne e) t p := by
  have hne_c : Fintype.card e.Vertex ≤ n := hn
  simp only [dpStepJoin, mem_nubStates, List.mem_map]
  constructor
  · rintro ⟨p', hp', rfl⟩
    obtain ⟨r, s', hv', hm'⟩ := (ih p').mp hp'
    let s : Fin c → Option ℤ := fun i =>
      if i = src then optSub (s' src) (r dst)
      else if i = dst then optSub (s' dst) (r src) else s' i
    have hval : CwValidTuple (.join src dst hne e) t r s :=
      (cwValidTuple_join hirr).mpr ⟨s', hv', fun _ hs hd => by simp [s, hs, hd],
        by simp [s], by simp [s, hne.symm]⟩
    refine ⟨r, s, hval, hm'.1, by simp [dpJoinState], fun i => ⟨(hm'.2.2 i).1, ?_⟩⟩
    rw [getD_eq_getElem _ _ (by simp [dpJoinState, i.isLt])]
    simp only [dpJoinState, List.getElem_map, List.getElem_range]
    by_cases his : i = src
    · have hb_in := (cwValidTuple_bounds hne_c hv' src).2
      have hb_out := (cwValidTuple_bounds hn hval src).2
      dsimp only [s] at hb_out; simp only [↓reduceIte] at hb_out
      rw [his, (hm'.2.2 src).2, (hm'.2.2 dst).1]; simp only [beq_self_eq_true, ↓reduceIte, s]
      exact optSubNat_encodeOptZ hb_in hb_out
    · have hne_s : (i.val == src.val) = false := beq_false_of_ne (Fin.val_ne_of_ne his)
      by_cases hid : i = dst
      · have hb_in := (cwValidTuple_bounds hne_c hv' dst).2
        have hb_out := (cwValidTuple_bounds hn hval dst).2
        dsimp only [s] at hb_out; simp only [hne.symm, ↓reduceIte] at hb_out
        rw [hid, (hm'.2.2 dst).2, (hm'.2.2 src).1]
        simp only [beq_false_of_ne (Fin.val_ne_of_ne hne.symm), Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, s, hne.symm]
        exact optSubNat_encodeOptZ hb_in hb_out
      · rw [(hm'.2.2 i).2]; simp [hne_s, beq_false_of_ne (Fin.val_ne_of_ne hid), s, his, hid]
  · rintro ⟨r, s, hval, hm⟩
    obtain ⟨s', hv', hother, hsrc, hdst⟩ := (cwValidTuple_join hirr).mp hval
    have hm' := dpStateMatches_dpVec n r s'
    refine ⟨dpVec n r s', (ih _).mpr ⟨r, s', hv', hm'⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · refine List.ext_getElem (by simp [hm.1, dpJoinState, hm'.1]) fun i hi1 hi2 => ?_
      rw [hm.1] at hi2
      have h1 := (hm'.2.2 ⟨i, hi2⟩).1; have hm_i := (hm.2.2 ⟨i, hi2⟩).1; dsimp only at h1 hm_i
      rw [getD_eq_getElem _ _ (by simp [hm'.1, hi2])] at h1
      rw [getD_eq_getElem _ _ (by simpa [hm.1] using hi2)] at hm_i
      simp [dpJoinState, h1, hm_i]
    · unfold dpJoinState
      refine List.ext_getElem (by simp [hm.2.1]) fun i hi1 hi2 => ?_
      rw [List.length_map, List.length_range] at hi1
      have hm_i := (hm.2.2 ⟨i, hi1⟩).2; dsimp only at hm_i; rw [getD_eq_getElem _ _ hi2] at hm_i
      simp only [List.getElem_map, List.getElem_range]
      by_cases his : (⟨i, hi1⟩ : Fin c) = src
      · have hb_in := (cwValidTuple_bounds hne_c hv' src).2
        have hb_out := (cwValidTuple_bounds hn hval src).2; rw [hsrc] at hb_out
        have hbeq_s : (i == src.val) = true := beq_iff_eq.mpr (congrArg Fin.val his)
        simp only [hbeq_s, ↓reduceIte]
        have h2 := (hm'.2.2 ⟨i, hi1⟩).2; dsimp only at h2
        have hss' : s' ⟨i, hi1⟩ = s' src := by rw [his]
        rw [h2, hss', (hm'.2.2 dst).1, optSubNat_encodeOptZ hb_in hb_out, ← hsrc, ← his, hm_i]
      · have hne_s : (i == src.val) = false := beq_false_of_ne fun he => his (Fin.ext he)
        by_cases hid : (⟨i, hi1⟩ : Fin c) = dst
        · have hb_in := (cwValidTuple_bounds hne_c hv' dst).2
          have hb_out := (cwValidTuple_bounds hn hval dst).2; rw [hdst] at hb_out
          have hbeq_d : (i == dst.val) = true := beq_iff_eq.mpr (congrArg Fin.val hid)
          simp only [hne_s, Bool.false_eq_true, ↓reduceIte, hbeq_d]
          have h2 := (hm'.2.2 ⟨i, hi1⟩).2; dsimp only at h2
          have hsd' : s' ⟨i, hi1⟩ = s' dst := by rw [hid]
          rw [h2, hsd', (hm'.2.2 src).1, optSubNat_encodeOptZ hb_in hb_out, ← hdst, ← hid, hm_i]
        · rw [(hm'.2.2 ⟨i, hi1⟩).2]
          simp only [hne_s, beq_false_of_ne fun he => hid (Fin.ext he),
            Bool.false_eq_true, ↓reduceIte]
          rw [← hother ⟨i, hi1⟩ his hid, hm_i]

private lemma cwDpFold_spec {c : ℕ} (n : ℕ) (tCaps : List ℕ) :
    ∀ (e : CwExpr c) (offset : ℕ) (stk : List CwDPTable),
      CwIrredundant e → offset + cwVertexCount e ≤ n →
      ∃ tbl : CwDPTable,
        (cwPostorder e).foldl (cwDpStep c (n, tCaps)) (offset, stk) =
          (offset + cwVertexCount e, tbl :: stk) ∧
        ∀ p, p ∈ tbl ↔ DPStateValid n e (tAt e offset tCaps) p
  | .empty, offset, stk, _, _ => by
    have hstep : cwDpStep c (n, tCaps) (offset, stk) .empty =
        (offset, dpStepEmpty c :: stk) := by simp [cwDpStep, cwDpStepCode, cwTokCode_empty]
    refine ⟨dpStepEmpty c, ?_, dpTableCorrect_empty _⟩
    simp [cwPostorder_empty, cwVertexCount_empty, hstep]
  | .vertex l, offset, stk, _, hoff => by
    have hn : 1 ≤ n := by simp only [cwVertexCount_vertex] at hoff; omega
    have hstep : cwDpStep c (n, tCaps) (offset, stk) (.vertex l) =
        (offset + 1, dpStepVertex c n l.val (tCaps.getD offset 0) :: stk) := by
      simp [cwDpStep, cwDpStepCode, cwTokCode_vertex]
    have ht0 : tAt (.vertex l) offset tCaps () = tCaps.getD offset 0 := by
      simp [tAt, cwVertexIdx_vertex]
    exact ⟨dpStepVertex c n l.val (tCaps.getD offset 0),
      by simp [cwPostorder_vertex, cwVertexCount_vertex, hstep],
      fun p => by rw [← ht0]; exact dpTableCorrect_vertex hn l _ p⟩
  | .union e₁ e₂, offset, stk, hirr, hoff => by
    simp only [cwVertexCount_union] at hoff
    obtain ⟨tbl₁, hf1, hc1⟩ := cwDpFold_spec n tCaps e₁ offset stk hirr.1 (by omega)
    obtain ⟨tbl₂, hf2, hc2⟩ :=
      cwDpFold_spec n tCaps e₂ (offset + cwVertexCount e₁) (tbl₁ :: stk) hirr.2 (by omega)
    have hstep : cwDpStep c (n, tCaps) (offset + cwVertexCount e₁ + cwVertexCount e₂,
        tbl₂ :: tbl₁ :: stk) .union =
        (offset + cwVertexCount e₁ + cwVertexCount e₂, dpStepUnion c n tbl₁ tbl₂ :: stk) := by
      simp [cwDpStep, cwDpStepCode, cwTokCode_union]
    have hcard : Fintype.card (CwExpr.union e₁ e₂).Vertex ≤ n := by
      rw [card_cwExprVertex_eq_cwVertexCount]; simp only [cwVertexCount_union]; omega
    refine ⟨dpStepUnion c n tbl₁ tbl₂, by simp only [cwPostorder_union, List.foldl_append,
      List.foldl_cons, List.foldl_nil, cwVertexCount_union]; rw [hf1, hf2, ← Nat.add_assoc, hstep,
      Nat.add_assoc], fun p => ?_⟩
    refine dpTableCorrect_union hcard (fun p => by rw [hc1 p]; rfl) (fun p => ?_) p
    have heq : (fun y : e₂.Vertex => tAt (.union e₁ e₂) offset tCaps (.inr y)) =
        tAt e₂ (offset + cwVertexCount e₁) tCaps := by
      funext y; simp [tAt, cwVertexIdx_union_inr, Nat.add_assoc]
    rw [hc2 p, heq]
  | .join src dst hne e, offset, stk, hirr, hoff => by
    simp only [cwVertexCount_join] at hoff
    obtain ⟨tbl, hf, hc⟩ := cwDpFold_spec n tCaps e offset stk hirr.1 hoff
    have hstep : cwDpStep c (n, tCaps) (offset + cwVertexCount e, tbl :: stk) (.join src dst) =
        (offset + cwVertexCount e, dpStepJoin c src.val dst.val tbl :: stk) := by
      simp [cwDpStep, cwDpStepCode, cwTokCode_join]
    have hcard : Fintype.card (CwExpr.join src dst hne e).Vertex ≤ n := by
      rw [card_cwExprVertex_eq_cwVertexCount]; simp only [cwVertexCount_join]; omega
    have ht_eq : tAt (.join src dst hne e) offset tCaps = tAt e offset tCaps := by
      funext v; simp [tAt, cwVertexIdx_join]
    exact ⟨dpStepJoin c src.val dst.val tbl, by simp [cwPostorder_join, List.foldl_append, hf,
      List.foldl_cons, List.foldl_nil, hstep, cwVertexCount_join],
      fun p => by rw [ht_eq]; exact dpTableCorrect_join hirr hcard hc p⟩
  | .relabel src dst hne e, offset, stk, hirr, hoff => by
    simp only [cwVertexCount_relabel] at hoff
    obtain ⟨tbl, hf, hc⟩ := cwDpFold_spec n tCaps e offset stk hirr hoff
    have hstep : cwDpStep c (n, tCaps) (offset + cwVertexCount e, tbl :: stk) (.relabel src dst) =
        (offset + cwVertexCount e, dpStepRelabel c n src.val dst.val tbl :: stk) := by
      simp [cwDpStep, cwDpStepCode, cwTokCode_relabel]
    have hcard : Fintype.card (CwExpr.relabel src dst hne e).Vertex ≤ n := by
      rw [card_cwExprVertex_eq_cwVertexCount]; simp only [cwVertexCount_relabel]; omega
    have ht_eq : tAt (.relabel src dst hne e) offset tCaps = tAt e offset tCaps := by
      funext v; simp [tAt, cwVertexIdx_relabel]
    refine ⟨dpStepRelabel c n src.val dst.val tbl, ?_, fun p => by
      rw [ht_eq]; exact dpTableCorrect_relabel hcard hc p⟩
    simp [cwPostorder_relabel, List.foldl_append, hf, cwVertexCount_relabel, hstep]

private lemma tAt_zero_eq_clamp {c : ℕ} (x : CwHarmlessSetInstance c)
    (hlen : x.thresholds.length = cwVertexCount x.expr) :
    tAt x.expr 0 (x.thresholds.map fun tv => min (x.thresholds.length + 1) tv) =
      fun v => min (x.thresholdOf v) (x.thresholds.length + 1) := by
  funext v
  have hv_lt : cwVertexIdx x.expr v < x.thresholds.length := hlen ▸ cwVertexIdx_lt x.expr v
  simp only [tAt, Nat.zero_add, CwHarmlessSetInstance.thresholdOf_def]
  rw [getD_eq_getElem _ _ (by simpa using hv_lt), List.getElem_map,
    getD_eq_getElem _ _ hv_lt, min_comm]

theorem decideCwHarmless_eq_true_iff (c : ℕ) (x : CwHarmlessSetInstance c) :
    decideCwHarmless c x = true ↔ x ∈ CwHarmlessSet c := by
  unfold decideCwHarmless
  rw [CwHarmlessSet_def]
  simp only [Bool.and_eq_true, checkCwIrredAndThresholds_eq_true_iff]
  constructor
  · rintro ⟨⟨hirr, hval⟩, hany⟩
    refine ⟨hirr, hval, ?_⟩
    let n := x.thresholds.length
    let tCaps := x.thresholds.map fun tv => min (n + 1) tv
    have hoff : 0 + cwVertexCount x.expr ≤ n := by simpa using hval.1.symm.le
    obtain ⟨tbl, hf, htbl⟩ := cwDpFold_spec n tCaps x.expr 0 [] hirr hoff
    have hf' : ((cwPostorder x.expr).foldl (cwDpStep c (n, tCaps)) (0, [])).2.headD [] = tbl := by
      rw [hf]; rfl
    rw [hf'] at hany
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq] at hany
    obtain ⟨p, hp, hsum, hall⟩ := hany
    obtain ⟨r, s, hv, hm⟩ := (htbl p).mp hp
    have hcard : Fintype.card x.expr.Vertex ≤ n := by
      rw [card_cwExprVertex_eq_cwVertexCount]; simpa using hoff
    have hsum_eq : unaryListSum p.1 = ∑ i : Fin c, r i := by
      rw [unaryListSum_eq_sum, sum_eq_fin_sum p.1 hm.1]
      exact Finset.sum_congr rfl fun i _ => (hm.2.2 i).1
    have hge1 : ∀ i : Fin c, optGeOne (s i) := fun i => by
      have hb := (cwValidTuple_bounds hcard hv i).2
      rw [optGeOne_iff_encodeOptZ hb, ← (hm.2.2 i).2]
      exact hall (p.2.getD i.val 0) (by
        rw [getD_eq_getElem _ _ (hm.2.1 ▸ i.isLt)]; exact List.getElem_mem _)
    have hclamp : HasHarmlessSet x.expr.graph (tAt x.expr 0 tCaps) (min (n + 1) x.k) :=
      (cwValidTuple_root_iff x.expr (tAt x.expr 0 tCaps) (min (n + 1) x.k)).mpr
        ⟨r, s, hv, hsum_eq ▸ hsum, hge1⟩
    rw [tAt_zero_eq_clamp x hval.1] at hclamp
    obtain ⟨S, hS, hSc⟩ := (hasHarmlessSet_clamp_iff x.expr.graph x.thresholdOf n
      (min (n + 1) x.k) hcard).mp hclamp
    refine ⟨S, hS, ?_⟩
    by_cases hkn : x.k ≤ n + 1
    · rwa [min_eq_right hkn] at hSc
    · have hk_gt : n + 1 ≤ S.card := by
        have := min_eq_left (Nat.le_of_not_ge hkn); omega
      have hcard_univ : S.card ≤ n := (Finset.card_le_univ S).trans hcard
      omega
  · rintro ⟨hirr, hval, S, hS, hSc⟩
    refine ⟨⟨hirr, hval⟩, ?_⟩
    let n := x.thresholds.length
    let tCaps := x.thresholds.map fun tv => min (n + 1) tv
    have hoff : 0 + cwVertexCount x.expr ≤ n := by simpa using hval.1.symm.le
    obtain ⟨tbl, hf, htbl⟩ := cwDpFold_spec n tCaps x.expr 0 [] hirr hoff
    have hf' : ((cwPostorder x.expr).foldl (cwDpStep c (n, tCaps)) (0, [])).2.headD [] = tbl := by
      rw [hf]; rfl
    rw [hf']
    have hcard : Fintype.card x.expr.Vertex ≤ n := by
      rw [card_cwExprVertex_eq_cwVertexCount]; simpa using hoff
    have hclamp : HasHarmlessSet x.expr.graph (tAt x.expr 0 tCaps) (min (n + 1) x.k) := by
      rw [tAt_zero_eq_clamp x hval.1]
      exact (hasHarmlessSet_clamp_iff x.expr.graph x.thresholdOf n (min (n + 1) x.k) hcard).mpr
        ⟨S, hS, (Nat.min_le_right _ _).trans hSc⟩
    obtain ⟨r, s, hv, hsum, hge1⟩ :=
      (cwValidTuple_root_iff x.expr (tAt x.expr 0 tCaps) (min (n + 1) x.k)).mp hclamp
    let p := dpVec n r s
    have hm := dpStateMatches_dpVec n r s
    have hp : p ∈ tbl := (htbl p).mpr ⟨r, s, hv, hm⟩
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq]
    refine ⟨p, hp, ?_, fun b hb => ?_⟩
    · rw [unaryListSum_eq_sum, sum_eq_fin_sum p.1 hm.1]
      have heq : (∑ i : Fin c, p.1.getD i.val 0) = ∑ i : Fin c, r i :=
        Finset.sum_congr rfl fun i _ => (hm.2.2 i).1
      rw [heq]; exact hsum
    · simp only [p, dpVec, List.mem_map, List.mem_finRange] at hb
      obtain ⟨i, _, rfl⟩ := hb
      exact (optGeOne_iff_encodeOptZ (cwValidTuple_bounds hcard hv i).2).mp (hge1 i)

end CwDPExactness

/-! ### Part 3: Unconditional Table Size Bounds and Polynomial-Time Certificates -/

section PolyTimeCwDP

private def CwBoundedState (c n : ℕ) (p : CwDPState) : Prop :=
  p.1.length = c ∧ p.2.length = c ∧ (∀ a ∈ p.1, a ≤ n) ∧ (∀ b ∈ p.2, b ≤ 2 * n + 2)

private lemma cwBoundedState_dpStepEmpty (c n : ℕ) :
    (dpStepEmpty c).Nodup ∧ ∀ p ∈ dpStepEmpty c, CwBoundedState c n p := by
  refine ⟨List.nodup_singleton _, fun p hp => ?_⟩
  simp only [dpStepEmpty, List.mem_singleton] at hp; subst hp
  exact ⟨List.length_replicate, List.length_replicate,
    fun _ h => by simp only [List.mem_replicate] at h; omega,
    fun _ h => by simp only [List.mem_replicate] at h; omega⟩

private lemma cwBoundedState_dpStepVertex (c n l tv : ℕ) (htv : tv ≤ n + 1) :
    (dpStepVertex c n l tv).Nodup ∧ ∀ p ∈ dpStepVertex c n l tv, CwBoundedState c n p := by
  unfold dpStepVertex
  split_ifs with hbad
  · exact ⟨List.nodup_nil, fun _ h => by simp at h⟩
  · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le] at hbad
    obtain ⟨hn, hl⟩ := hbad
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_self, and_true, Prod.mk.injEq, and_true]
      intro h
      have h0 := congrArg (fun xs : List ℕ => xs.getD l 0) h
      rw [getD_eq_getElem _ _ (by simp [hl]), List.getElem_replicate,
        getD_eq_getElem _ _ (by simp [hl]), List.getElem_map, List.getElem_range] at h0
      simp at h0
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨List.length_replicate, by simp, fun a ha => ?_, fun b hb => ?_⟩
        · simp only [List.mem_replicate] at ha; omega
        · simp only [List.mem_map, List.mem_range] at hb
          obtain ⟨i, _, rfl⟩ := hb; split_ifs <;> omega
      · refine ⟨by simp, by simp, fun a ha => ?_, fun b hb => ?_⟩
        · simp only [List.mem_map, List.mem_range] at ha
          obtain ⟨i, _, rfl⟩ := ha; split_ifs <;> omega
        · simp only [List.mem_map, List.mem_range] at hb
          obtain ⟨i, _, rfl⟩ := hb; split_ifs <;> omega

private lemma cwBoundedState_dpUnionPair (c n : ℕ) (p₁ p₂ : CwDPState)
    (h1 : CwBoundedState c n p₁) (h2 : CwBoundedState c n p₂) :
    CwBoundedState c n (dpUnionPair c n p₁ p₂) := by
  refine ⟨by simp [dpUnionPair], by simp [dpUnionPair], fun a ha => ?_, fun b hb => ?_⟩
  · simp only [dpUnionPair, List.mem_map, List.mem_range] at ha
    obtain ⟨i, _, rfl⟩ := ha; exact Nat.min_le_right _ _
  · simp only [dpUnionPair, List.mem_map, List.mem_range] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    have hb1 : p₁.2.getD i 0 ≤ 2 * n + 2 := by
      rw [getD_eq_getElem _ _ (h1.2.1 ▸ hi)]; exact h1.2.2.2 _ (List.getElem_mem _)
    have hb2 : p₂.2.getD i 0 ≤ 2 * n + 2 := by
      rw [getD_eq_getElem _ _ (h2.2.1 ▸ hi)]; exact h2.2.2.2 _ (List.getElem_mem _)
    unfold optMinNat; split_ifs <;> omega

private lemma cwBoundedState_dpJoinState (c n src dst : ℕ) (p : CwDPState)
    (h : CwBoundedState c n p) : CwBoundedState c n (dpJoinState c src dst p) := by
  refine ⟨h.1, by simp [dpJoinState], h.2.2.1, fun b hb => ?_⟩
  simp only [dpJoinState, List.mem_map, List.mem_range] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  have hbi : p.2.getD i 0 ≤ 2 * n + 2 := by
    rw [getD_eq_getElem _ _ (h.2.1 ▸ hi)]; exact h.2.2.2 _ (List.getElem_mem _)
  unfold optSubNat; split_ifs <;> omega

private lemma cwBoundedState_dpRelabelState (c n src dst : ℕ) (p : CwDPState)
    (h : CwBoundedState c n p) : CwBoundedState c n (dpRelabelState c n src dst p) := by
  have getD_snd_le : ∀ k : ℕ, p.2.getD k 0 ≤ 2 * n + 2 := fun k => by
    by_cases hkc : k < c
    · rw [getD_eq_getElem _ _ (h.2.1 ▸ hkc)]; exact h.2.2.2 _ (List.getElem_mem _)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.2.1]; omega)]; simp
  refine ⟨by simp [dpRelabelState], by simp [dpRelabelState], fun a ha => ?_, fun b hb => ?_⟩
  · simp only [dpRelabelState, List.mem_map, List.mem_range] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    have hai : p.1.getD i 0 ≤ n := by
      rw [getD_eq_getElem _ _ (h.1 ▸ hi)]; exact h.2.2.1 _ (List.getElem_mem _)
    split_ifs <;> [omega; exact Nat.min_le_right _ _; exact hai]
  · simp only [dpRelabelState, List.mem_map, List.mem_range] at hb
    obtain ⟨i, _, rfl⟩ := hb
    have hbs := getD_snd_le src; have hbd := getD_snd_le dst; have hbi := getD_snd_le i
    unfold optMinNat; split_ifs <;> omega

private def CwDPAccInv (c n : ℕ) (consumed : List (CwTok c)) (acc : CwDPAcc) : Prop :=
  acc.2.length ≤ consumed.length ∧
    ∀ tbl ∈ acc.2, tbl.Nodup ∧ ∀ p ∈ tbl, CwBoundedState c n p

private lemma cwDPAccInv_preserve {c : ℕ} (x : CwHarmlessSetInstance c)
    (consumed : List (CwTok c)) (acc : CwDPAcc) (tok : CwTok c)
    (h : CwDPAccInv c x.thresholds.length consumed acc) :
    CwDPAccInv c x.thresholds.length (consumed ++ [tok])
      (cwDpStep c (x.thresholds.length, x.thresholds.map (min (x.thresholds.length + 1)))
        acc tok) := by
  let n := x.thresholds.length
  let tCaps := x.thresholds.map (min (n + 1))
  have hacc_len : acc.2.length ≤ consumed.length := h.1
  have hmono : ∀ tbl ∈ acc.2, tbl.Nodup ∧ ∀ p ∈ tbl, CwBoundedState c n p := h.2
  cases tok with
  | empty =>
    have hstep : cwDpStep c (n, tCaps) acc .empty = (acc.1, dpStepEmpty c :: acc.2) := by
      simp [cwDpStep, cwDpStepCode, cwTokCode_empty]
    rw [hstep]
    refine ⟨by simp only [List.length_cons, List.length_append]; omega, fun tbl htbl => ?_⟩
    rcases List.mem_cons.mp htbl with rfl | hmem
    · exact cwBoundedState_dpStepEmpty c n
    · exact hmono tbl hmem
  | vertex l =>
    have hstep : cwDpStep c (n, tCaps) acc (.vertex l) =
        (acc.1 + 1, dpStepVertex c n l.val (tCaps.getD acc.1 0) :: acc.2) := by
      simp [cwDpStep, cwDpStepCode, cwTokCode_vertex]
    rw [hstep]
    have htv : tCaps.getD acc.1 0 ≤ n + 1 := by
      by_cases hlt : acc.1 < tCaps.length
      · rw [getD_eq_getElem _ _ hlt]
        have hm := List.getElem_mem hlt
        simp only [tCaps, List.mem_map] at hm; obtain ⟨_, _, hw⟩ := hm; rw [← hw]
        exact min_le_left _ _
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
    refine ⟨by simp only [List.length_cons, List.length_append]; omega, fun tbl htbl => ?_⟩
    rcases List.mem_cons.mp htbl with rfl | hmem
    · exact cwBoundedState_dpStepVertex c n l.val _ htv
    · exact hmono tbl hmem
  | union =>
    have hstep : cwDpStep c (n, tCaps) acc .union =
        (acc.1, dpStepUnion c n (acc.2.tail.headD []) (acc.2.headD []) :: acc.2.tail.tail) := by
      simp [cwDpStep, cwDpStepCode, cwTokCode_union]
    rw [hstep]
    have hlen_tail : acc.2.tail.tail.length ≤ acc.2.length := by
      cases hstk : acc.2 with
      | nil => simp
      | cons a tl => cases tl with | nil => simp | cons _ _ => simp; omega
    have h1 : ∀ p ∈ acc.2.tail.headD [], CwBoundedState c n p := by
      cases hstk : acc.2 with
      | nil => simp
      | cons a tl =>
        cases tl with
        | nil => simp
        | cons b r => exact (hmono b (by simp [hstk])).2
    have h2 : ∀ p ∈ acc.2.headD [], CwBoundedState c n p := by
      cases hstk : acc.2 with
      | nil => simp
      | cons a r => exact (hmono a (by simp [hstk])).2
    refine ⟨by simp only [List.length_cons, List.length_append]; omega, fun tbl htbl => ?_⟩
    rcases List.mem_cons.mp htbl with rfl | hmem
    · refine ⟨nodup_nubStates _, fun p hp => ?_⟩
      unfold dpStepUnion at hp; rw [mem_nubStates] at hp
      simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨p₁, hp1, p₂, hp2, rfl⟩ := hp
      exact cwBoundedState_dpUnionPair c n p₁ p₂ (h1 p₁ hp1) (h2 p₂ hp2)
    · exact hmono tbl (List.mem_of_mem_tail (List.mem_of_mem_tail hmem))
  | join src dst =>
    have hstep : cwDpStep c (n, tCaps) acc (.join src dst) =
        (acc.1, dpStepJoin c src.val dst.val (acc.2.headD []) :: acc.2.tail) := by
      simp [cwDpStep, cwDpStepCode, cwTokCode_join]
    rw [hstep]
    have hlen_tail : acc.2.tail.length ≤ acc.2.length := by cases acc.2 <;> simp
    have hhd : ∀ p ∈ acc.2.headD [], CwBoundedState c n p := by
      cases hstk : acc.2 with | nil => simp | cons a r => exact (hmono a (by simp [hstk])).2
    refine ⟨by simp only [List.length_cons, List.length_append]; omega, fun tbl htbl => ?_⟩
    rcases List.mem_cons.mp htbl with rfl | hmem
    · refine ⟨nodup_nubStates _, fun p hp => ?_⟩
      unfold dpStepJoin at hp; rw [mem_nubStates, List.mem_map] at hp
      obtain ⟨p', hp', rfl⟩ := hp
      exact cwBoundedState_dpJoinState c n src.val dst.val p' (hhd p' hp')
    · exact hmono tbl (List.mem_of_mem_tail hmem)
  | relabel src dst =>
    have hstep : cwDpStep c (n, tCaps) acc (.relabel src dst) =
        (acc.1, dpStepRelabel c n src.val dst.val (acc.2.headD []) :: acc.2.tail) := by
      simp [cwDpStep, cwDpStepCode, cwTokCode_relabel]
    rw [hstep]
    have hlen_tail : acc.2.tail.length ≤ acc.2.length := by cases acc.2 <;> simp
    have hhd : ∀ p ∈ acc.2.headD [], CwBoundedState c n p := by
      cases hstk : acc.2 with | nil => simp | cons a r => exact (hmono a (by simp [hstk])).2
    refine ⟨by simp only [List.length_cons, List.length_append]; omega, fun tbl htbl => ?_⟩
    rcases List.mem_cons.mp htbl with rfl | hmem
    · refine ⟨nodup_nubStates _, fun p hp => ?_⟩
      unfold dpStepRelabel at hp; rw [mem_nubStates, List.mem_map] at hp
      obtain ⟨p', hp', rfl⟩ := hp
      exact cwBoundedState_dpRelabelState c n src.val dst.val p' (hhd p' hp')
    · exact hmono tbl (List.mem_of_mem_tail hmem)

private lemma cwDPTable_card_bound {c n : ℕ} {tbl : CwDPTable}
    (hnd : tbl.Nodup) (hb : ∀ p ∈ tbl, CwBoundedState c n p) :
    tbl.length ≤ ((n + 1) * (2 * n + 3)) ^ c := by
  classical
  let f : {p : CwDPState // p ∈ tbl} → (Fin c → Fin (n + 1)) × (Fin c → Fin (2 * n + 3)) :=
    fun ⟨p, hp⟩ =>
      (fun i => ⟨p.1.getD i.val 0, by
        have h := hb p hp
        have hi1 : i.val < p.1.length := h.1 ▸ i.isLt
        rw [getD_eq_getElem _ _ hi1]
        exact Nat.lt_succ_of_le (h.2.2.1 _ (List.getElem_mem hi1))⟩,
       fun i => ⟨p.2.getD i.val 0, by
        have h := hb p hp
        have hi2 : i.val < p.2.length := h.2.1 ▸ i.isLt
        rw [getD_eq_getElem _ _ hi2]
        have hb2 := h.2.2.2 _ (List.getElem_mem hi2); omega⟩)
  have hinj : Function.Injective f := by
    rintro ⟨p₁, hp1⟩ ⟨p₂, hp2⟩ heq
    have h1 := hb p₁ hp1; have h2 := hb p₂ hp2
    have heq1 := congrArg Prod.fst heq; have heq2 := congrArg Prod.snd heq
    apply Subtype.ext; refine Prod.ext ?_ ?_
    · refine List.ext_getElem (h1.1.trans h2.1.symm) fun i hi1 hi2 => ?_
      have hi : i < c := h1.1 ▸ hi1
      have hfi := congrArg (fun g => (g ⟨i, hi⟩).val) heq1
      dsimp only [f] at hfi; rwa [getD_eq_getElem _ _ hi1, getD_eq_getElem _ _ hi2] at hfi
    · refine List.ext_getElem (h1.2.1.trans h2.2.1.symm) fun i hi1 hi2 => ?_
      have hi : i < c := h1.2.1 ▸ hi1
      have hfi := congrArg (fun g => (g ⟨i, hi⟩).val) heq2
      dsimp only [f] at hfi; rwa [getD_eq_getElem _ _ hi1, getD_eq_getElem _ _ hi2] at hfi
  let _ : Fintype {p : CwDPState // p ∈ tbl} := Fintype.ofFinite _
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, ← Nat.mul_pow] at hle
  have hcard : tbl.length = Fintype.card {p : CwDPState // p ∈ tbl} := by
    rw [← tbl.toFinset_card_of_nodup hnd, ← Fintype.card_coe tbl.toFinset]
    exact Fintype.card_congr ⟨fun a => ⟨a.1, List.mem_toFinset.mp a.2⟩,
      fun a => ⟨a.1, List.mem_toFinset.mpr a.2⟩, fun _ => rfl, fun _ => rfl⟩
  omega

private lemma cwDPAccInv_size_bound {c : ℕ} {x : CwHarmlessSetInstance c}
    {consumed : List (CwTok c)} {acc : CwDPAcc}
    (hpref : consumed <+: cwPostorder x.expr)
    (hidx : acc.1 ≤ consumed.length)
    (hinv : CwDPAccInv c x.thresholds.length consumed acc) :
    (encCwDPAcc acc).length ≤
      2 * (encCwHarmlessSet c x).length +
        (encCwHarmlessSet c x).length *
          (2 * (((((encCwHarmlessSet c x).length + 1) *
            (2 * (encCwHarmlessSet c x).length + 3)) ^ c) *
            (2 * (c * (8 * (encCwHarmlessSet c x).length + 10) + 2) + 2)) + 2) + 2 := by
  let L := (encCwHarmlessSet c x).length
  let n := x.thresholds.length
  have hcon_le : consumed.length ≤ L := hpref.length_le.trans (cwPostorder_len_le_enc c x)
  have hn_le : n ≤ L := thresholds_len_le_enc c x
  have hidx_le : acc.1 ≤ L := hidx.trans hcon_le
  have hstk_le : acc.2.length ≤ L := hinv.1.trans hcon_le
  have hp_le : ∀ p : CwDPState, CwBoundedState c n p →
      (encCwDPState p).length ≤ c * (8 * L + 10) + 2 := by
    intro p hp
    have hl1 := length_encList_le_mul encUnary p.1 n fun a ha => by
      simp only [encUnary_apply, List.length_replicate]; exact hp.2.2.1 a ha
    have hl2 := length_encList_le_mul encUnary p.2 (2 * n + 2) fun b hb => by
      simp only [encUnary_apply, List.length_replicate]; exact hp.2.2.2 b hb
    rw [hp.1] at hl1; rw [hp.2.1] at hl2
    have hl1' : (encList encUnary p.1).length ≤ c * (2 * L + 2) :=
      hl1.trans (Nat.mul_le_mul_left c (by omega))
    have hl2' : (encList encUnary p.2).length ≤ c * (4 * L + 6) :=
      hl2.trans (Nat.mul_le_mul_left c (by omega))
    change (encPair (encList encUnary) (encList encUnary) p).length ≤ _
    rw [length_encPair]; nlinarith
  have htbl_le : ∀ tbl ∈ acc.2,
      (encCwDPTable tbl).length ≤
        ((L + 1) * (2 * L + 3)) ^ c * (2 * (c * (8 * L + 10) + 2) + 2) := by
    intro tbl htbl
    obtain ⟨hnd, hb⟩ := hinv.2 tbl htbl
    have hcard' : tbl.length ≤ ((L + 1) * (2 * L + 3)) ^ c :=
      (cwDPTable_card_bound hnd hb).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) c)
    exact (length_encList_le_mul encCwDPState tbl (c * (8 * L + 10) + 2)
      fun p hp => hp_le p (hb p hp)).trans (Nat.mul_le_mul_right _ hcard')
  have hlist' : (encList encCwDPTable acc.2).length ≤
      L * (2 * (((L + 1) * (2 * L + 3)) ^ c * (2 * (c * (8 * L + 10) + 2) + 2)) + 2) :=
    (length_encList_le_mul encCwDPTable acc.2 _ htbl_le).trans (Nat.mul_le_mul_right _ hstk_le)
  change (encPair encUnary (encList encCwDPTable) acc).length ≤ _
  rw [length_encPair]; simp only [encUnary_apply, List.length_replicate]
  dsimp only [L] at hidx_le hlist'; omega

private theorem computableInPolyTime_optMinNat :
    ComputableInPolyTime (fun p : ℕ × ℕ => optMinNat p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold optMinNat
  have ha := ComputableInPolyTime.fst encUnary encUnary
  have hb := ComputableInPolyTime.snd encUnary encUnary
  exact (ComputableInPolyTime.unary_beq ha (ComputableInPolyTime.const 0)).ite' hb
    ((ComputableInPolyTime.unary_beq hb (ComputableInPolyTime.const 0)).ite' ha
      ComputableInPolyTime.unary_min)

private theorem computableInPolyTime_optSubNat :
    ComputableInPolyTime (fun p : ℕ × ℕ => optSubNat p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold optSubNat
  have ha := ComputableInPolyTime.fst encUnary encUnary
  exact (ComputableInPolyTime.unary_beq ha (ComputableInPolyTime.const 0)).ite'
    (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.unary_sub' ha (ComputableInPolyTime.snd encUnary encUnary))

private theorem computableInPolyTime_nubStates :
    ComputableInPolyTime nubStates encCwDPTable encCwDPTable := by
  unfold nubStates
  have hstep : ComputableInPolyTime (fun p : CwDPTable × CwDPState =>
      if p.1.any (fun a => a == p.2) then p.1 else p.1 ++ [p.2])
      (encPair (encList encCwDPState) encCwDPState) (encList encCwDPState) := by
    have hacc := ComputableInPolyTime.fst (encList encCwDPState) encCwDPState
    have hst := ComputableInPolyTime.snd (encList encCwDPState) encCwDPState
    have hany : ComputableInPolyTime (fun p : CwDPTable × CwDPState =>
        p.1.any fun a => a == p.2) (encPair (encList encCwDPState) encCwDPState) encBool := by
      refine ComputableInPolyTime.anyWithInput hacc ?_
      exact (ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
        (hst.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl
    have hsnoc := (ComputableInPolyTime.listAppend encCwDPState).comp (hacc.prod
      ((ComputableInPolyTime.cons encCwDPState).comp
        (hst.prod (ComputableInPolyTime.const (encOut := encList encCwDPState) []))))
    exact hany.ite' hacc hsnoc
  refine (ComputableInPolyTime.foldl_spec
    (ComputableInPolyTime.id' (encIn := encList encCwDPState))
    (ComputableInPolyTime.const (encOut := encList encCwDPState) []) hstep
    (fun _ consumed acc => List.Sublist acc consumed) (fun _ => List.Sublist.refl _)
    (fun _ consumed acc st _ hsub => ?_) PolyBounded.self
    (fun l consumed acc hpref hsub => (length_encList_sublist encCwDPState hsub).trans
      (length_encList_sublist encCwDPState hpref.sublist))).1
  split_ifs
  · exact hsub.trans (List.sublist_append_left ..)
  · exact hsub.append (List.Sublist.refl [st])

private theorem computableInPolyTime_dpStepVertex (c : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => dpStepVertex c p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encCwDPTable := by
  unfold dpStepVertex
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hl : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hbad := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.unary_beq hn (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const c) hl)
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (List.range c).map fun i =>
      if i == p.1.2 then p.2 + p.1.1 + 1 else 0) encIn (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range c)) ?_
    have hp := ComputableInPolyTime.fst encIn encUnary
    have hval := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.snd _ _).comp hp) (hn.comp hp)) (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd encIn encUnary)
      (hl.comp hp)).ite' hval (ComputableInPolyTime.const 0)
  have hr1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (List.range c).map fun i =>
      if i == p.1.2 then 1 else 0) encIn (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range c)) ?_
    exact (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd encIn encUnary)
      (hl.comp (ComputableInPolyTime.fst encIn encUnary))).ite'
        (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  have hst0 := ((ComputableInPolyTime.const (encOut := encList encUnary)
    (List.replicate c 0)).prod hs).of_enc_eq (encD := encCwDPState) fun _ => rfl
  have hst1 := (hr1.prod hs).of_enc_eq (encD := encCwDPState) fun _ => rfl
  have htbl := (ComputableInPolyTime.cons encCwDPState).comp (hst0.prod
    ((ComputableInPolyTime.cons encCwDPState).comp
      (hst1.prod (ComputableInPolyTime.const (encOut := encCwDPTable) []))))
  exact hbad.ite' (ComputableInPolyTime.const (encOut := encCwDPTable) []) htbl

private theorem computableInPolyTime_dpStepUnion (c : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × CwDPTable × CwDPTable => dpStepUnion c p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encCwDPTable encCwDPTable)) encCwDPTable := by
  unfold dpStepUnion
  let encIn := encPair encUnary (encPair encCwDPTable encCwDPTable)
  have hn : ComputableInPolyTime (fun p : ℕ × CwDPTable × CwDPTable => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have ht1 : ComputableInPolyTime (fun p : ℕ × CwDPTable × CwDPTable => p.2.1)
      encIn encCwDPTable := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have ht2 : ComputableInPolyTime (fun p : ℕ × CwDPTable × CwDPTable => p.2.2)
      encIn encCwDPTable := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hflat : ComputableInPolyTime
      (fun p : ℕ × CwDPTable × CwDPTable =>
        p.2.1.flatMap fun p₁ => p.2.2.map fun p₂ => dpUnionPair c p.1 p₁ p₂)
      encIn encCwDPTable := by
    refine ComputableInPolyTime.flatMapWithInput ht1 ?_
    refine ComputableInPolyTime.mapWithInput (ht2.comp (ComputableInPolyTime.fst _ _)) ?_
    let encCtx := encPair (encPair encIn encCwDPState) encCwDPState
    have hn' := hn.comp
      ((ComputableInPolyTime.fst encIn encCwDPState).comp
        (ComputableInPolyTime.fst (encPair encIn encCwDPState) encCwDPState))
    have hp1 := (ComputableInPolyTime.snd encIn encCwDPState).comp
      (ComputableInPolyTime.fst (encPair encIn encCwDPState) encCwDPState)
    have hp2 := ComputableInPolyTime.snd (encPair encIn encCwDPState) encCwDPState
    have hr : ComputableInPolyTime
        (fun q : ((ℕ × CwDPTable × CwDPTable) × CwDPState) × CwDPState =>
          (List.range c).map fun i => min (q.1.2.1.getD i 0 + q.2.1.getD i 0) q.1.1.1)
        encCtx (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.const (encOut := encList encUnary) (List.range c)) ?_
      have hq := ComputableInPolyTime.fst encCtx encUnary
      have hi := ComputableInPolyTime.snd encCtx encUnary
      have ha := ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.fst _ _).comp (hp1.comp hq)) hi 0
      have hb := ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.fst _ _).comp (hp2.comp hq)) hi 0
      exact ComputableInPolyTime.unary_min.comp
        ((ComputableInPolyTime.unary_add' ha hb).prod (hn'.comp hq))
    have hs : ComputableInPolyTime
        (fun q : ((ℕ × CwDPTable × CwDPTable) × CwDPState) × CwDPState =>
          (List.range c).map fun i => optMinNat (q.1.2.2.getD i 0) (q.2.2.getD i 0))
        encCtx (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.const (encOut := encList encUnary) (List.range c)) ?_
      have hq := ComputableInPolyTime.fst encCtx encUnary
      have hi := ComputableInPolyTime.snd encCtx encUnary
      have ha := ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp (hp1.comp hq)) hi 0
      have hb := ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp (hp2.comp hq)) hi 0
      exact computableInPolyTime_optMinNat.comp (ha.prod hb)
    exact (hr.prod hs).of_enc_eq fun _ => rfl
  exact computableInPolyTime_nubStates.comp hflat

private theorem computableInPolyTime_dpStepJoin (c : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × CwDPTable => dpStepJoin c p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encCwDPTable) encCwDPTable := by
  unfold dpStepJoin
  let encIn := encPair (encPair encUnary encUnary) encCwDPTable
  have hsrc : ComputableInPolyTime (fun p : (ℕ × ℕ) × CwDPTable => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hdst : ComputableInPolyTime (fun p : (ℕ × ℕ) × CwDPTable => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hmap : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × CwDPTable => p.2.map (dpJoinState c p.1.1 p.1.2))
      encIn encCwDPTable := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _) ?_
    let encCtx := encPair encIn encCwDPState
    have hq := ComputableInPolyTime.fst encIn encCwDPState
    have hp := ComputableInPolyTime.snd encIn encCwDPState
    have hr := (ComputableInPolyTime.fst _ _).comp hp
    have hs : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × CwDPTable) × CwDPState => (dpJoinState c q.1.1.1 q.1.1.2 q.2).2)
        encCtx (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.const (encOut := encList encUnary) (List.range c)) ?_
      have hc := ComputableInPolyTime.fst encCtx encUnary
      have hi := ComputableInPolyTime.snd encCtx encUnary
      have hr_c := hr.comp hc
      have hs_c := (ComputableInPolyTime.snd _ _).comp (hp.comp hc)
      have hsrc_c := hsrc.comp (hq.comp hc); have hdst_c := hdst.comp (hq.comp hc)
      have hrsrc := ComputableInPolyTime.listGetDWithInput hr_c hsrc_c 0
      have hrdst := ComputableInPolyTime.listGetDWithInput hr_c hdst_c 0
      have hsi := ComputableInPolyTime.listGetDWithInput hs_c hi 0
      exact (ComputableInPolyTime.unary_beq hi hsrc_c).ite'
        (computableInPolyTime_optSubNat.comp (hsi.prod hrdst))
        ((ComputableInPolyTime.unary_beq hi hdst_c).ite'
          (computableInPolyTime_optSubNat.comp (hsi.prod hrsrc)) hsi)
    exact (hr.prod hs).of_enc_eq fun _ => rfl
  exact computableInPolyTime_nubStates.comp hmap

private theorem computableInPolyTime_dpStepRelabel (c : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) × CwDPTable => dpStepRelabel c p.1 p.2.1.1 p.2.1.2 p.2.2)
      (encPair encUnary (encPair (encPair encUnary encUnary) encCwDPTable)) encCwDPTable := by
  unfold dpStepRelabel
  let encIn := encPair encUnary (encPair (encPair encUnary encUnary) encCwDPTable)
  have hn : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) × CwDPTable => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hsrc : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) × CwDPTable => p.2.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hdst : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) × CwDPTable => p.2.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have htbl : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) × CwDPTable => p.2.2)
      encIn encCwDPTable := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hmap : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) × CwDPTable => p.2.2.map (dpRelabelState c p.1 p.2.1.1 p.2.1.2))
      encIn encCwDPTable := by
    refine ComputableInPolyTime.mapWithInput htbl ?_
    let encCtx := encPair encIn encCwDPState
    have hq := ComputableInPolyTime.fst encIn encCwDPState
    have hp := ComputableInPolyTime.snd encIn encCwDPState
    have hr : ComputableInPolyTime
        (fun q : (ℕ × (ℕ × ℕ) × CwDPTable) × CwDPState =>
          (dpRelabelState c q.1.1 q.1.2.1.1 q.1.2.1.2 q.2).1) encCtx (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.const (encOut := encList encUnary) (List.range c)) ?_
      have hc := ComputableInPolyTime.fst encCtx encUnary
      have hi := ComputableInPolyTime.snd encCtx encUnary
      have hr_c := (ComputableInPolyTime.fst _ _).comp (hp.comp hc)
      have hsrc_c := hsrc.comp (hq.comp hc); have hdst_c := hdst.comp (hq.comp hc)
      have hrsrc := ComputableInPolyTime.listGetDWithInput hr_c hsrc_c 0
      have hrdst := ComputableInPolyTime.listGetDWithInput hr_c hdst_c 0
      have hri := ComputableInPolyTime.listGetDWithInput hr_c hi 0
      have hadd := ComputableInPolyTime.unary_min.comp
        ((ComputableInPolyTime.unary_add' hrsrc hrdst).prod (hn.comp (hq.comp hc)))
      exact (ComputableInPolyTime.unary_beq hi hsrc_c).ite' (ComputableInPolyTime.const 0)
        ((ComputableInPolyTime.unary_beq hi hdst_c).ite' hadd hri)
    have hs : ComputableInPolyTime
        (fun q : (ℕ × (ℕ × ℕ) × CwDPTable) × CwDPState =>
          (dpRelabelState c q.1.1 q.1.2.1.1 q.1.2.1.2 q.2).2) encCtx (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.const (encOut := encList encUnary) (List.range c)) ?_
      have hc := ComputableInPolyTime.fst encCtx encUnary
      have hi := ComputableInPolyTime.snd encCtx encUnary
      have hs_c := (ComputableInPolyTime.snd _ _).comp (hp.comp hc)
      have hsrc_c := hsrc.comp (hq.comp hc); have hdst_c := hdst.comp (hq.comp hc)
      have hssrc := ComputableInPolyTime.listGetDWithInput hs_c hsrc_c 0
      have hsdst := ComputableInPolyTime.listGetDWithInput hs_c hdst_c 0
      have hsi := ComputableInPolyTime.listGetDWithInput hs_c hi 0
      exact (ComputableInPolyTime.unary_beq hi hsrc_c).ite' (ComputableInPolyTime.const 0)
        ((ComputableInPolyTime.unary_beq hi hdst_c).ite'
          (computableInPolyTime_optMinNat.comp (hssrc.prod hsdst)) hsi)
    exact (hr.prod hs).of_enc_eq fun _ => rfl
  exact computableInPolyTime_nubStates.comp hmap

private theorem computableInPolyTime_cwDpStep (c : ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × CwDPAcc) × CwTok c => cwDpStep c p.1.1 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) encCwDPAcc) (encCwTok c))
      encCwDPAcc := by
  let encPar := encPair encUnary (encList encUnary)
  let encTri := encPair encUnary (encPair encUnary encUnary)
  have hmap : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × CwDPAcc) × CwTok c => (p.1, cwTokCode p.2))
      (encPair (encPair encPar encCwDPAcc) (encCwTok c))
      (encPair (encPair encPar encCwDPAcc) encTri) :=
    (ComputableInPolyTime.fst _ _).prod
      ((computableInPolyTime_cwTokCode c).comp (ComputableInPolyTime.snd _ _))
  have hcode : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × CwDPAcc) × (ℕ × ℕ × ℕ) => cwDpStepCode c p.1.1 p.1.2 p.2)
      (encPair (encPair encPar encCwDPAcc) encTri) encCwDPAcc := by
    unfold cwDpStepCode
    let encIn := encPair (encPair encPar encCwDPAcc) encTri
    have hn : ComputableInPolyTime (fun p : ((ℕ × List ℕ) × CwDPAcc) × (ℕ × ℕ × ℕ) => p.1.1.1)
        encIn encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hcaps : ComputableInPolyTime
        (fun p : ((ℕ × List ℕ) × CwDPAcc) × (ℕ × ℕ × ℕ) => p.1.1.2) encIn (encList encUnary) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hidx : ComputableInPolyTime (fun p : ((ℕ × List ℕ) × CwDPAcc) × (ℕ × ℕ × ℕ) => p.1.2.1)
        encIn encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hstk : ComputableInPolyTime (fun p : ((ℕ × List ℕ) × CwDPAcc) × (ℕ × ℕ × ℕ) => p.1.2.2)
        encIn (encList encCwDPTable) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hk : ComputableInPolyTime (fun p : ((ℕ × List ℕ) × CwDPAcc) × (ℕ × ℕ × ℕ) => p.2.1)
        encIn encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have ha : ComputableInPolyTime (fun p : ((ℕ × List ℕ) × CwDPAcc) × (ℕ × ℕ × ℕ) => p.2.2.1)
        encIn encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hb : ComputableInPolyTime (fun p : ((ℕ × List ℕ) × CwDPAcc) × (ℕ × ℕ × ℕ) => p.2.2.2)
        encIn encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have h0 := (hidx.prod ((ComputableInPolyTime.cons encCwDPTable).comp
      ((ComputableInPolyTime.const (dpStepEmpty c)).prod hstk))).of_enc_eq
        (encD := encCwDPAcc) fun _ => rfl
    have h1 := ((ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1)).prod
      ((ComputableInPolyTime.cons encCwDPTable).comp
        (((computableInPolyTime_dpStepVertex c).comp
          ((hn.prod ha).prod (ComputableInPolyTime.listGetDWithInput hcaps hidx 0))).prod
          hstk))).of_enc_eq (encD := encCwDPAcc) fun _ => rfl
    have h2 : ComputableInPolyTime
        (fun p : ((ℕ × List ℕ) × CwDPAcc) × (ℕ × ℕ × ℕ) =>
          (p.1.2.1, dpStepUnion c p.1.1.1 (p.1.2.2.tail.headD []) (p.1.2.2.headD []) ::
            p.1.2.2.tail.tail))
        encIn encCwDPAcc := by
      have ht2 := (ComputableInPolyTime.headD (encA := encCwDPTable) []).comp hstk
      have htail := (ComputableInPolyTime.listTail encCwDPTable).comp hstk
      have ht1 := (ComputableInPolyTime.headD (encA := encCwDPTable) []).comp htail
      have hrest := (ComputableInPolyTime.listTail encCwDPTable).comp htail
      exact (hidx.prod ((ComputableInPolyTime.cons encCwDPTable).comp
        (((computableInPolyTime_dpStepUnion c).comp (hn.prod (ht1.prod ht2))).prod
          hrest))).of_enc_eq fun _ => rfl
    have h3 : ComputableInPolyTime
        (fun p : ((ℕ × List ℕ) × CwDPAcc) × (ℕ × ℕ × ℕ) =>
          (p.1.2.1, dpStepJoin c p.2.2.1 p.2.2.2 (p.1.2.2.headD []) :: p.1.2.2.tail))
        encIn encCwDPAcc := by
      have ht := (ComputableInPolyTime.headD (encA := encCwDPTable) []).comp hstk
      have htail := (ComputableInPolyTime.listTail encCwDPTable).comp hstk
      exact (hidx.prod ((ComputableInPolyTime.cons encCwDPTable).comp
        (((computableInPolyTime_dpStepJoin c).comp ((ha.prod hb).prod ht)).prod
          htail))).of_enc_eq fun _ => rfl
    have h4 : ComputableInPolyTime
        (fun p : ((ℕ × List ℕ) × CwDPAcc) × (ℕ × ℕ × ℕ) =>
          (p.1.2.1, dpStepRelabel c p.1.1.1 p.2.2.1 p.2.2.2 (p.1.2.2.headD []) :: p.1.2.2.tail))
        encIn encCwDPAcc := by
      have ht := (ComputableInPolyTime.headD (encA := encCwDPTable) []).comp hstk
      have htail := (ComputableInPolyTime.listTail encCwDPTable).comp hstk
      exact (hidx.prod ((ComputableInPolyTime.cons encCwDPTable).comp
        (((computableInPolyTime_dpStepRelabel c).comp (hn.prod ((ha.prod hb).prod ht))).prod
          htail))).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.unary_beq hk (ComputableInPolyTime.const 0)).ite' h0
      ((ComputableInPolyTime.unary_beq hk (ComputableInPolyTime.const 1)).ite' h1
        ((ComputableInPolyTime.unary_beq hk (ComputableInPolyTime.const 2)).ite' h2
          ((ComputableInPolyTime.unary_beq hk (ComputableInPolyTime.const 3)).ite' h3 h4)))
  exact hcode.comp hmap

private theorem computableInPolyTime_unaryListSum :
    ComputableInPolyTime unaryListSum (encList encUnary) encUnary := by
  unfold unaryListSum
  have hsum_le : ∀ xs : List ℕ, xs.sum ≤ (encList encUnary xs).length := by
    intro xs; induction xs with
    | nil => simp
    | cons a t ih =>
      rw [List.sum_cons, encList_cons, List.length_append, length_frame, encUnary_apply,
        List.length_replicate]; omega
  exact (ComputableInPolyTime.foldl_spec (ComputableInPolyTime.id' (encIn := encList encUnary))
    (ComputableInPolyTime.const 0) ComputableInPolyTime.unary_add
    (fun _ consumed acc => acc = consumed.sum) (fun _ => rfl)
    (fun _ _ _ _ _ heq => by simp [heq]) PolyBounded.self (fun _ consumed _ hpref heq => by
      simp only [encUnary_apply, List.length_replicate, heq]
      exact (hsum_le consumed).trans (length_encList_sublist encUnary hpref.sublist))).1

private theorem computableInPolyTime_decideCwHarmless (c : ℕ) :
    ComputableInPolyTime (decideCwHarmless c) (encCwHarmlessSet c) encBool := by
  unfold decideCwHarmless
  let encIn := encCwHarmlessSet c
  have hn : ComputableInPolyTime (fun x : CwHarmlessSetInstance c => x.thresholds.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (cwTok_polyTime_thresholds c)
  have hcaps : ComputableInPolyTime
      (fun x : CwHarmlessSetInstance c =>
        x.thresholds.map fun tv => min (x.thresholds.length + 1) tv)
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput (cwTok_polyTime_thresholds c) ?_
    have hn1 := ComputableInPolyTime.unary_add'
      (hn.comp (ComputableInPolyTime.fst encIn encNat)) (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.binary_min_unary' hn1 (ComputableInPolyTime.snd encIn encNat)
  have hS : PolyBounded (fun x : CwHarmlessSetInstance c => (encCwHarmlessSet c x).length)
      (fun x => (encCwHarmlessSet c x).length) := PolyBounded.self
  have hP := hS.mul (((PolyBounded.const 2).mul
    ((((hS.add (PolyBounded.const 1)).mul
      (((PolyBounded.const 2).mul hS).add (PolyBounded.const 3))).pow c).mul
      ((PolyBounded.const 2).mul (((PolyBounded.const c).mul
        (((PolyBounded.const 8).mul hS).add (PolyBounded.const 10))).add
          (PolyBounded.const 2)) |>.add (PolyBounded.const 2)))).add (PolyBounded.const 2))
  have hsize : PolyBounded (fun x : CwHarmlessSetInstance c => (encCwHarmlessSet c x).length)
      (fun x => 2 * (encCwHarmlessSet c x).length + (encCwHarmlessSet c x).length * (2 * (
        ((((encCwHarmlessSet c x).length + 1) * (2 * (encCwHarmlessSet c x).length + 3)) ^ c) *
        (2 * (c * (8 * (encCwHarmlessSet c x).length + 10) + 2) + 2)) + 2) + 2) :=
    (((PolyBounded.const 2).mul hS).add hP).add (PolyBounded.const 2)
  have hfold := ComputableInPolyTime.foldlWith_spec (hn.prod hcaps) (cwTok_polyTime_postorder c)
    (ComputableInPolyTime.const ((0, []) : CwDPAcc)) (computableInPolyTime_cwDpStep c)
    (fun x consumed acc => acc.1 ≤ consumed.length ∧ CwDPAccInv c x.thresholds.length consumed acc)
    (fun _ => ⟨le_rfl, le_rfl, fun _ h => by simp at h⟩)
    (fun x consumed acc tok _ hinv => ⟨by
      cases tok <;> simp [cwDpStep, cwDpStepCode, cwTokCode_empty, cwTokCode_vertex,
        cwTokCode_union, cwTokCode_join, cwTokCode_relabel] <;> have h1 := hinv.1 <;> omega,
      cwDPAccInv_preserve x consumed acc tok hinv.2⟩)
    hsize (fun x consumed acc hpref hinv => cwDPAccInv_size_bound hpref hinv.1 hinv.2)
  have htbl := (ComputableInPolyTime.headD (encA := encCwDPTable) []).comp
    ((ComputableInPolyTime.snd _ _).comp hfold.1)
  have hkCap := ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)) (cwTok_polyTime_k c)
  have hany : ComputableInPolyTime (fun x : CwHarmlessSetInstance c =>
      (((cwPostorder x.expr).foldl (cwDpStep c (x.thresholds.length, x.thresholds.map fun tv =>
        min (x.thresholds.length + 1) tv)) (0, [])).2.headD []).any fun p =>
        decide (min (x.thresholds.length + 1) x.k ≤ unaryListSum p.1) &&
          p.2.all fun b => (b == 0) || decide (x.thresholds.length + 2 ≤ b)) encIn encBool := by
    refine ComputableInPolyTime.anyWithInput htbl ?_
    have hx := ComputableInPolyTime.fst encIn encCwDPState
    have hp := ComputableInPolyTime.snd encIn encCwDPState
    have hge_k := ComputableInPolyTime.unary_le' (hkCap.comp hx)
      (computableInPolyTime_unaryListSum.comp ((ComputableInPolyTime.fst _ _).comp hp))
    have hall : ComputableInPolyTime (fun q : CwHarmlessSetInstance c × CwDPState =>
        q.2.2.all fun b => (b == 0) || decide (q.1.thresholds.length + 2 ≤ b))
        (encPair encIn encCwDPState) encBool := by
      refine ComputableInPolyTime.allWithInput ((ComputableInPolyTime.snd _ _).comp hp) ?_
      have hq := ComputableInPolyTime.fst (encPair encIn encCwDPState) encUnary
      have hb := ComputableInPolyTime.snd (encPair encIn encCwDPState) encUnary
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.unary_beq hb (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.unary_le' (ComputableInPolyTime.unary_add'
          (hn.comp (hx.comp hq)) (ComputableInPolyTime.const 2)) hb)
    exact ComputableInPolyTime.bool_and' hge_k hall
  exact (ComputableInPolyTime.bool_and'
    (computableInPolyTime_checkCwIrredAndThresholds c) hany).of_enc_eq fun _ => rfl
/-- **Theorem 6** (`cliqueth`, `main.tex:1537–1539`): For every fixed clique-width bound `c`, the
**Harmless Set** problem on irredundant `c`-expressions is solvable in polynomial time (`P`). -/
theorem cliqueth (c : ℕ) : CwHarmlessSet c ∈ P (encCwHarmlessSet c) :=
  ⟨decideCwHarmless c, computableInPolyTime_decideCwHarmless c,
    fun x => (decideCwHarmless_eq_true_iff c x).symm⟩
end PolyTimeCwDP
/-! ### Part 4: Joint Non-Vacuity Witness for Theorem 6 -/
/-- Joint non-vacuity witness for **Theorem 6**: on the irredundant 3-expression `pathExpr4`
representing `P_4`, thresholds `[1, 2, 2, 1]` admit a harmless set of size `2` (`yes` instance),
while target size `3` is rejected (`no` instance). -/
theorem cwHarmlessSet_nonvacuity_witness :
    ({ expr := pathExpr4, thresholds := [1, 2, 2, 1], k := 2 } :
      CwHarmlessSetInstance 3) ∈ CwHarmlessSet 3 ∧
    ({ expr := pathExpr4, thresholds := [1, 2, 2, 1], k := 3 } :
      CwHarmlessSetInstance 3) ∉ CwHarmlessSet 3 := by
  have hYes : decideCwHarmless 3 ⟨pathExpr4, [1, 2, 2, 1], 2⟩ = true := by decide
  have hNo : decideCwHarmless 3 ⟨pathExpr4, [1, 2, 2, 1], 3⟩ = false := by decide
  exact ⟨(decideCwHarmless_eq_true_iff 3 _).mp hYes,
    fun h => by rw [← decideCwHarmless_eq_true_iff] at h; simp [hNo] at h⟩
end Papers.arxiv_2111_06267
