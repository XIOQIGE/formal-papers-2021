module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.SolverBitsCore

/-!
# Bit-Level Branch Dispatch, Case 4 Partitioning, and Mask Leaf Bridge

This module implements all deterministic branching (`isTwinBridgeBits`, `findCase1Bits`,
`findCase2Bits`, `findCase3Bits`, `pickBranchBits`, `rawChildBits`, `branchChildBits`),
Case 4 greedy partitioning (`twinSeedBits`, `greedyExtendBits`, `case4Y1Bits`, `case4Y2Bits`),
and binary-mask leaf decoding (`rankInSetBits`, `pickTwoColorBits`, `incMaskBits`,
`padTwoListBits`, `maskAdjBits`) in `List Bool`, proving exact equivalence with the `Fin n`
constructions of `SolverDispatch`, `SolverCase4`, and `SolverMask`.

## Main declarations

- **Encoding exactness and set-bit helpers**: `AdjBitsRel.eq_encodeFinGraph`,
  `ListBitsRel.eq_encodeFinListBits`, `SetBitsRel.card_eq`, `firstIdx_le_of_lt`.
- **Branching and children**: `isTwinBridgeBits`, `isTwinBridgeBits_eq_true_iff`,
  `findCase1Bits`, `findCase2Bits`, `findCase3Bits`, `pickBranchBits`, `pickBranchBits_le`,
  `pickBranchBits_spec`, `rawChildBits`, `branchChildBits`, `branchChildBits_spec`.
- **Case 4 and mask decoding**: `twinSeedStepBits`, `twinSeedBits`, `twinSeedBits_spec`,
  `greedyStepBits`, `greedyExtendBits`, `greedyExtendBits_spec`, `case4Y1Bits`, `case4Y2Bits`,
  `rankInSetBits`, `pickTwoColorBits`, `MaskBitsRel`, `incMaskBits`, `MaskBitsRel.inc`,
  `padTwoListBits`, `padTwoListBits_eq`, `maskAdjBits`, `maskAdjBits_eq`.

## Source correspondence

Supports the `Turing.FinTM2` bit-array encoding of Cases 1–4 in
`main.tex` (`arXiv:2104.06547v1`), Section 2 (`main.tex:200--534`).
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

/-! ### 1. Encoding Exactness, Minimum-Index Selection, and Set-Bit Helpers -/

section BitSetHelpers

theorem AdjBitsRel.eq_encodeFinGraph {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) : adj = encodeFinGraph ⟨n, G⟩ := by
  have henc := adjBitsRel_encodeFinGraph G
  refine List.ext_getElem (hadj.length_eq.trans henc.length_eq.symm) fun k hk₁ hk₂ ↦ ?_
  have hlt : k < n * n := by rwa [← hadj.length_eq]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; simp at hlt
  let u : Fin n := ⟨k / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr (by rwa [mul_comm])⟩
  let v : Fin n := ⟨k % n, Nat.mod_lt k hn_pos⟩
  have hk_eq : u.1 * n + v.1 = k := by
    dsimp only [u, v]
    rw [mul_comm]
    exact Nat.div_add_mod k n
  have h1 := hadj.getD_eq u v
  have h2 := henc.getD_eq u v
  have h3 := h1.trans h2.symm
  rw [hk_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂] at h3
  exact h3

theorem ListBitsRel.eq_encodeFinListBits {n : ℕ} {L : Fin n → Finset (Fin 3)} {l : List Bool}
    (hl : ListBitsRel L l) : l = encodeFinListBits L := by
  have henc := listBitsRel_encodeFinListBits L
  refine List.ext_getElem (hl.length_eq.trans henc.length_eq.symm) fun k hk₁ hk₂ ↦ ?_
  have hlt : k < 3 * n := by rwa [← hl.length_eq]
  let v : Fin n := ⟨k / 3, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
  let c : Fin 3 := ⟨k % 3, Nat.mod_lt k (by decide)⟩
  have hk_eq : v.1 * 3 + c.1 = k := by
    dsimp only [v, c]
    omega
  have h1 := hl.getD_eq v c
  have h2 := henc.getD_eq v c
  have h3 := h1.trans h2.symm
  rw [hk_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂] at h3
  exact h3

theorem SetBitsRel.card_eq {n : ℕ} {S : Finset (Fin n)} {s : List Bool} (hs : SetBitsRel S s) :
    ((List.range n).filter fun v ↦ s.getD v false).length = S.card := by
  have hmap : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hmap, List.filter_map, List.length_map]
  have hcongr : (List.finRange n).filter ((fun v ↦ s.getD v false) ∘ Fin.val) =
      (List.finRange n).filter (fun v : Fin n ↦ decide (v ∈ S)) :=
    List.filter_congr fun v _ ↦ by dsimp only [Function.comp_apply]; rw [hs.getD_eq v]
  rw [hcongr]
  have hnd : ((List.finRange n).filter fun v : Fin n ↦ decide (v ∈ S)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext v; simp

theorem setBitsRel_empty (n : ℕ) : SetBitsRel (∅ : Finset (Fin n)) (List.replicate n false) :=
  SetBitsRel.of_spec (List.length_replicate) fun v ↦ by
    have h : (List.replicate n false)[v.1]? = some false := by
      simp [v.2]
    rw [List.getD_eq_getElem?_getD, h]
    simp

theorem setBitsRel_insert {n : ℕ} {S : Finset (Fin n)} {s : List Bool} (hs : SetBitsRel S s)
    (u : Fin n) : SetBitsRel (insert u S) (s.set u.1 true) := by
  refine SetBitsRel.of_spec (by rw [List.length_set, hs.length_eq]) fun v ↦ ?_
  have hu_len : u.1 < s.length := hs.length_eq ▸ u.2
  have hv_len : v.1 < (s.set u.1 true).length := by rw [List.length_set, hs.length_eq]; exact v.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_len, Option.getD_some,
    List.getElem_set]
  by_cases huv : u.1 = v.1
  · have hvu : v = u := Fin.ext huv.symm
    subst hvu
    simp
  · have hvu_ne : v ≠ u := fun h ↦ huv (congrArg Fin.val h).symm
    simp only [huv, ↓reduceIte, Finset.mem_insert, hvu_ne, false_or]
    have hv_len' : v.1 < s.length := hs.length_eq ▸ v.2
    have hget := hs.getD_eq v
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_len', Option.getD_some] at hget
    exact hget

private lemma find?_range_le {bound x u : ℕ} {P : ℕ → Bool}
    (hx : x < bound) (hPx : P x = true) (hfind : (List.range bound).find? P = some u) :
    u ≤ x := by
  induction bound with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.find?_append] at hfind
    cases hfk : (List.range k).find? P with
    | some y =>
      rw [hfk] at hfind
      change some y = some u at hfind
      obtain rfl := Option.some.inj hfind
      by_cases hxk : x < k
      · exact ih hxk hfk
      · have hy : y < k := List.mem_range.mp (List.mem_of_find?_eq_some hfk)
        omega
    | none =>
      rw [hfk, Option.none_or, List.find?_cons, List.find?_nil] at hfind
      by_cases hxk : x < k
      · have hf := List.find?_eq_none.mp hfk x (List.mem_range.mpr hxk)
        rw [hPx] at hf
        exact False.elim (hf rfl)
      · have hxk_eq : x = k := by omega
        subst hxk_eq
        simp [hPx] at hfind
        omega

theorem firstIdx_le_of_lt {bound x : ℕ} {P : ℕ → Bool} (hx : x < bound) (hPx : P x = true) :
    firstIdx bound P ≤ x := by
  have hlt : firstIdx bound P < bound := (firstIdx_lt_iff bound P).mpr ⟨x, hx, hPx⟩
  have hf := firstIdx_eq_find? bound P
  simp only [hlt, ↓reduceIte] at hf
  exact find?_range_le hx hPx hf

private lemma list_head?_filter {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter p).head? = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.find?_cons]
    cases p x <;> simp [ih]

private lemma bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

end BitSetHelpers

/-! ### 2. Bit-Level Twin-Bridge Check, Branch Dispatch, and Branch Children -/

section BranchBits

/-- Bit-level check for `IsTwinBridgeVertex G S L v` on `Fin n`. -/
def isTwinBridgeBits (adj fr : List Bool) (n v : ℕ) : Bool :=
  let headOk := frameS fr v && decide (frameLCard fr n v = 3) &&
    decide (frameNbrs3Count adj fr n v = 4) && decide (frameNbrsLe2Count adj fr n v = 2)
  let u₁ := firstIdx n fun w ↦ frameNbr adj fr n v w && decide (frameLCard fr n w ≤ 2)
  let u₂ := firstIdx n fun w ↦
    decide (u₁ < w) && frameNbr adj fr n v w && decide (frameLCard fr n w ≤ 2)
  let pCount := ((List.range n).filter fun w ↦ frameNbr adj fr n u₁ w && decide (w ≠ v)).length
  let p := firstIdx n fun w ↦ frameNbr adj fr n u₁ w && decide (w ≠ v)
  headOk && decide (u₁ < u₂) && decide (u₂ < n) && decide (pCount = 1) && decide (p < n) &&
    ((List.range 3).all fun c ↦ frameL fr n u₁ c == frameL fr n u₂ c) &&
    decide (frameLCard fr n u₁ = 2) &&
    frameS fr p && decide (p ≠ v) && decide (frameLCard fr n p = 3) &&
    !(adj.getD (v * n + p) false) &&
    ((List.range n).all fun w ↦
      frameNbr adj fr n u₁ w == (decide (w = v) || decide (w = p))) &&
    ((List.range n).all fun w ↦
      frameNbr adj fr n u₂ w == (decide (w = v) || decide (w = p))) &&
    decide (frameDeg adj fr n p ≤ 6) && decide (frameNbrsLe2Count adj fr n p ≤ 3)

lemma isTwinBridgeBits_def (adj fr : List Bool) (n v : ℕ) :
    isTwinBridgeBits adj fr n v =
      let headOk := frameS fr v && decide (frameLCard fr n v = 3) &&
        decide (frameNbrs3Count adj fr n v = 4) && decide (frameNbrsLe2Count adj fr n v = 2)
      let u₁ := firstIdx n fun w ↦ frameNbr adj fr n v w && decide (frameLCard fr n w ≤ 2)
      let u₂ := firstIdx n fun w ↦
        decide (u₁ < w) && frameNbr adj fr n v w && decide (frameLCard fr n w ≤ 2)
      let pCount := ((List.range n).filter fun w ↦
        frameNbr adj fr n u₁ w && decide (w ≠ v)).length
      let p := firstIdx n fun w ↦ frameNbr adj fr n u₁ w && decide (w ≠ v)
      headOk && decide (u₁ < u₂) && decide (u₂ < n) && decide (pCount = 1) && decide (p < n) &&
        ((List.range 3).all fun c ↦ frameL fr n u₁ c == frameL fr n u₂ c) &&
        decide (frameLCard fr n u₁ = 2) &&
        frameS fr p && decide (p ≠ v) && decide (frameLCard fr n p = 3) &&
        !(adj.getD (v * n + p) false) &&
        ((List.range n).all fun w ↦
          frameNbr adj fr n u₁ w == (decide (w = v) || decide (w = p))) &&
        ((List.range n).all fun w ↦
          frameNbr adj fr n u₂ w == (decide (w = v) || decide (w = p))) &&
        decide (frameDeg adj fr n p ≤ 6) &&
        decide (frameNbrsLe2Count adj fr n p ≤ 3) := by rfl

theorem isTwinBridgeBits_eq_true_iff {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (v : Fin n) :
    isTwinBridgeBits adj fr n v.1 = true ↔ IsTwinBridgeVertex G S L v := by
  rw [isTwinBridgeVertex_iff_mem]
  let P2 : ℕ → Bool := fun w ↦ frameNbr adj fr n v.1 w && decide (frameLCard fr n w ≤ 2)
  let u₁ := firstIdx n P2
  let P2' : ℕ → Bool := fun w ↦
    decide (u₁ < w) && frameNbr adj fr n v.1 w && decide (frameLCard fr n w ≤ 2)
  let u₂ := firstIdx n P2'
  let Qp : ℕ → Bool := fun w ↦ frameNbr adj fr n u₁ w && decide (w ≠ v.1)
  let pCount := ((List.range n).filter Qp).length
  let p := firstIdx n Qp
  have hP2_mem : ∀ w : Fin n, P2 w.1 = true ↔ w ∈ subListLeTwoNeighbors G S L v := fun w ↦ by
    simp only [P2, Bool.and_eq_true, frameNbr_eq hadj hfr v w, decide_eq_true_eq,
      frameLCard_eq hfr w, mem_subListLeTwoNeighbors, mem_subNeighbors]
  have hbool : ∀ a b : Bool, (a == b) = true ↔ (a = true ↔ b = true) := by decide
  constructor
  · intro h
    dsimp only [isTwinBridgeBits] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
      List.mem_range, hbool] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvS, hLv⟩, h4⟩, h2⟩, hu12⟩, hu2n⟩, _⟩, hpn⟩,
      hL12⟩, hLu1⟩, hpS⟩, hpv⟩, hLp⟩, hnadj⟩, hNu1⟩, hNu2⟩, hdegp⟩, hN2p⟩
    change u₁ < u₂ at hu12
    change u₂ < n at hu2n
    change p < n at hpn
    have hu1n : u₁ < n := hu12.trans hu2n
    let u₁' : Fin n := ⟨u₁, hu1n⟩
    let u₂' : Fin n := ⟨u₂, hu2n⟩
    let p' : Fin n := ⟨p, hpn⟩
    have hu12' : u₁' ≠ u₂' := fun heq ↦ by
      have hval : u₁ = u₂ := congrArg Fin.val heq
      omega
    have hu₁_mem : u₁' ∈ subListLeTwoNeighbors G S L v :=
      (hP2_mem u₁').mp (P_firstIdx (P := P2) hu1n)
    have hu₂_mem : u₂' ∈ subListLeTwoNeighbors G S L v := by
      have hp2' := P_firstIdx (P := P2') hu2n
      simp only [P2', Bool.and_eq_true] at hp2'
      have hp2_u2 : P2 u₂ = true := by
        simp only [P2, Bool.and_eq_true]
        exact ⟨hp2'.1.2, hp2'.2⟩
      exact (hP2_mem u₂').mp hp2_u2
    rw [hfr.frameS_eq v, decide_eq_true_eq] at hvS
    rw [frameLCard_eq hfr v] at hLv
    rw [frameNbrs3Count_eq hadj hfr v] at h4
    rw [frameNbrsLe2Count_eq hadj hfr v] at h2
    have hpair_eq : subListLeTwoNeighbors G S L v = {u₁', u₂'} := by
      refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
      · rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hu₁_mem
        · rw [Finset.mem_singleton.mp hw']; exact hu₂_mem
      · rw [h2, Finset.card_pair hu12']
    have hL12' : L u₁' = L u₂' := by
      ext c
      have hc := hL12 c.1 c.2
      change frameL fr n u₁ c.1 = true ↔ frameL fr n u₂ c.1 = true at hc
      rwa [hfr.frameL_eq u₁' c, hfr.frameL_eq u₂' c, decide_eq_true_eq, decide_eq_true_eq] at hc
    change frameLCard fr n u₁ = 2 at hLu1
    rw [frameLCard_eq hfr u₁'] at hLu1
    change frameS fr p = true at hpS
    rw [hfr.frameS_eq p', decide_eq_true_eq] at hpS
    change p ≠ v.1 at hpv
    have hpv' : p' ≠ v := fun heq ↦ hpv (congrArg Fin.val heq)
    change frameLCard fr n p = 3 at hLp
    rw [frameLCard_eq hfr p'] at hLp
    change adj.getD (v.1 * n + p) false = false at hnadj
    have hnadj' : ¬ G.Adj v p' := fun hadj_vp ↦ by
      have hbad := hadj.getD_eq v p'
      rw [decideAdj_eq_true.mpr hadj_vp] at hbad
      change adj.getD (v.1 * n + p) false = true at hbad
      rw [hbad] at hnadj
      cases hnadj
    have hNu1' : ∀ w, w ∈ subNeighbors G S u₁' ↔ w = v ∨ w = p' := fun w ↦ by
      have hw := hNu1 w.1 w.2
      change frameNbr adj fr n u₁ w.1 = true ↔ (decide (w.1 = v.1) || decide (w.1 = p)) = true
        at hw
      rw [frameNbr_eq hadj hfr u₁' w, decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq,
        decide_eq_true_eq] at hw
      exact hw.trans (or_congr (Fin.ext_iff (a := w) (b := v)).symm
        (Fin.ext_iff (a := w) (b := p')).symm)
    have hNu2' : ∀ w, w ∈ subNeighbors G S u₂' ↔ w = v ∨ w = p' := fun w ↦ by
      have hw := hNu2 w.1 w.2
      change frameNbr adj fr n u₂ w.1 = true ↔ (decide (w.1 = v.1) || decide (w.1 = p)) = true
        at hw
      rw [frameNbr_eq hadj hfr u₂' w, decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq,
        decide_eq_true_eq] at hw
      exact hw.trans (or_congr (Fin.ext_iff (a := w) (b := v)).symm
        (Fin.ext_iff (a := w) (b := p')).symm)
    change frameDeg adj fr n p ≤ 6 at hdegp
    rw [frameDeg_eq hadj hfr p'] at hdegp
    change frameNbrsLe2Count adj fr n p ≤ 3 at hN2p
    rw [frameNbrsLe2Count_eq hadj hfr p'] at hN2p
    refine ⟨hvS, hLv, h4, h2, u₁', u₂', p', hu12', fun w ↦ ?_, hL12', hLu1, hpS, hpv', hLp,
      hnadj', hNu1', hNu2', hdegp, hN2p⟩
    rw [hpair_eq, Finset.mem_insert, Finset.mem_singleton]
  · rintro ⟨hvS, hLv, h4, h2, a, b, p', hab, hN2, hLab, hLa, hpS, hpv, hLp, hnadj,
      hNa, hNb, hdegp, hN2p⟩
    have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := lt_or_gt_of_ne (Fin.val_ne_of_ne hab)
    have hordered : ∃ a₁ b₁ : Fin n, a₁.1 < b₁.1 ∧
        (∀ w, w ∈ subListLeTwoNeighbors G S L v ↔ w = a₁ ∨ w = b₁) ∧
        L a₁ = L b₁ ∧ (L a₁).card = 2 ∧
        (∀ w, w ∈ subNeighbors G S a₁ ↔ w = v ∨ w = p') ∧
        (∀ w, w ∈ subNeighbors G S b₁ ↔ w = v ∨ w = p') := by
      rcases hlt_or with hlt | hgt
      · exact ⟨a, b, hlt, hN2, hLab, hLa, hNa, hNb⟩
      · exact ⟨b, a, hgt, fun w ↦ (hN2 w).trans or_comm, hLab.symm, hLab ▸ hLa, hNb, hNa⟩
    rcases hordered with ⟨a₁, b₁, ha₁b₁, hN2', hL12, hLa₁, hNa₁, hNb₁⟩
    have hu1_lt : u₁ < n :=
      (firstIdx_lt_iff n P2).mpr ⟨a₁.1, a₁.2, (hP2_mem a₁).mpr ((hN2' a₁).mpr (Or.inl rfl))⟩
    have hu1_le : u₁ ≤ a₁.1 :=
      firstIdx_le_of_lt a₁.2 ((hP2_mem a₁).mpr ((hN2' a₁).mpr (Or.inl rfl)))
    have hu1_in : (⟨u₁, hu1_lt⟩ : Fin n) = a₁ ∨ (⟨u₁, hu1_lt⟩ : Fin n) = b₁ :=
      (hN2' ⟨u₁, hu1_lt⟩).mp ((hP2_mem ⟨u₁, hu1_lt⟩).mp (P_firstIdx hu1_lt))
    have hu1_eq : u₁ = a₁.1 := by
      rcases hu1_in with h | h
      · exact congrArg Fin.val h
      · have : u₁ = b₁.1 := congrArg Fin.val h; omega
    have hb₁_P2' : P2' b₁.1 = true := by
      have hp2 := (hP2_mem b₁).mpr ((hN2' b₁).mpr (Or.inr rfl))
      simp only [P2] at hp2
      simp only [P2', Bool.and_eq_true, decide_eq_true_eq] at hp2 ⊢
      exact ⟨⟨by omega, hp2.1⟩, hp2.2⟩
    have hu2_lt : u₂ < n := (firstIdx_lt_iff n P2').mpr ⟨b₁.1, b₁.2, hb₁_P2'⟩
    have hu2_le : u₂ ≤ b₁.1 := firstIdx_le_of_lt b₁.2 hb₁_P2'
    have hu2_P2' := P_firstIdx (P := P2') hu2_lt
    simp only [P2', Bool.and_eq_true, decide_eq_true_eq] at hu2_P2'
    have hu2_P2 : P2 u₂ = true := by
      simp only [P2, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hu2_P2'.1.2, hu2_P2'.2⟩
    have hu2_in : (⟨u₂, hu2_lt⟩ : Fin n) = a₁ ∨ (⟨u₂, hu2_lt⟩ : Fin n) = b₁ :=
      (hN2' ⟨u₂, hu2_lt⟩).mp ((hP2_mem ⟨u₂, hu2_lt⟩).mp hu2_P2)
    have hu2_eq : u₂ = b₁.1 := by
      rcases hu2_in with h | h
      · have hu2_eq_a1 : u₂ = a₁.1 := congrArg Fin.val h
        have hu1_lt_u2 : u₁ < u₂ := hu2_P2'.1.1
        omega
      · exact congrArg Fin.val h
    have hQp_iff : ∀ w : Fin n, Qp w.1 = true ↔ w = p' := fun w ↦ by
      have hw1 : frameNbr adj fr n u₁ w.1 = decide (w ∈ subNeighbors G S a₁) := by
        have := frameNbr_eq hadj hfr a₁ w
        rwa [← hu1_eq] at this
      simp only [Qp, Bool.and_eq_true, hw1, decide_eq_true_eq, hNa₁ w]
      constructor
      · rintro ⟨rfl | rfl, hnv⟩
        · exact absurd rfl hnv
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, fun h ↦ hpv (Fin.ext h)⟩
    have hp_lt : p < n := (firstIdx_lt_iff n Qp).mpr ⟨p'.1, p'.2, (hQp_iff p').mpr rfl⟩
    have hp_eq : p = p'.1 := by
      have hp_mem := (hQp_iff ⟨p, hp_lt⟩).mp (P_firstIdx hp_lt)
      exact congrArg Fin.val hp_mem
    have hpCount_eq : pCount = 1 := by
      have hmap : (List.finRange n).map Fin.val = List.range n :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      change ((List.range n).filter Qp).length = 1
      rw [← hmap, List.filter_map, List.length_map]
      have hnd : ((List.finRange n).filter (Qp ∘ Fin.val)).Nodup :=
        (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have hset : ((List.finRange n).filter (Qp ∘ Fin.val)).toFinset = {p'} := by
        ext w
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, Function.comp_apply,
          true_and, hQp_iff w, Finset.mem_singleton]
      rw [hset, Finset.card_singleton]
    have hnadj_bit : adj.getD (v.1 * n + p) false = false := by
      rw [hp_eq]
      have h := hadj.getD_eq v p'
      rw [h, Bool.eq_false_iff]
      intro hd
      exact hnadj (decideAdj_eq_true.mp hd)
    dsimp only [isTwinBridgeBits]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
      List.mem_range, hbool]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hu2_lt⟩, hpCount_eq⟩, hp_lt⟩, ?_⟩, ?_⟩, ?_⟩,
      ?_⟩, ?_⟩, hnadj_bit⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hfr.frameS_eq v, decide_eq_true_eq]; exact hvS
    · rw [frameLCard_eq hfr v]; exact hLv
    · rw [frameNbrs3Count_eq hadj hfr v]; exact h4
    · rw [frameNbrsLe2Count_eq hadj hfr v]; exact h2
    · change u₁ < u₂; omega
    · intro c hc
      let c' : Fin 3 := ⟨c, hc⟩
      change frameL fr n u₁ c'.1 = true ↔ frameL fr n u₂ c'.1 = true
      rw [hu1_eq, hu2_eq, hfr.frameL_eq a₁ c', hfr.frameL_eq b₁ c', hL12]
    · change frameLCard fr n u₁ = 2
      rw [hu1_eq, frameLCard_eq hfr a₁]; exact hLa₁
    · change frameS fr p = true
      rw [hp_eq, hfr.frameS_eq p', decide_eq_true_eq]; exact hpS
    · change p ≠ v.1
      rw [hp_eq]; exact fun h ↦ hpv (Fin.ext h)
    · change frameLCard fr n p = 3
      rw [hp_eq, frameLCard_eq hfr p']; exact hLp
    · intro w hw
      let w' : Fin n := ⟨w, hw⟩
      change frameNbr adj fr n u₁ w'.1 = true ↔ (decide (w'.1 = v.1) || decide (w'.1 = p)) = true
      rw [hu1_eq, hp_eq, frameNbr_eq hadj hfr a₁ w', decide_eq_true_eq, hNa₁ w',
        Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact or_congr Fin.ext_iff Fin.ext_iff
    · intro w hw
      let w' : Fin n := ⟨w, hw⟩
      change frameNbr adj fr n u₂ w'.1 = true ↔ (decide (w'.1 = v.1) || decide (w'.1 = p)) = true
      rw [hu2_eq, hp_eq, frameNbr_eq hadj hfr b₁ w', decide_eq_true_eq, hNb₁ w',
        Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact or_congr Fin.ext_iff Fin.ext_iff
    · change frameDeg adj fr n p ≤ 6
      rw [hp_eq, frameDeg_eq hadj hfr p']; exact hdegp
    · change frameNbrsLe2Count adj fr n p ≤ 3
      rw [hp_eq, frameNbrsLe2Count_eq hadj hfr p']; exact hN2p

/-- Bit-level least-index Case 1 branch vertex (`= n` when none exists). -/
def findCase1Bits (adj fr : List Bool) (n : ℕ) : ℕ :=
  firstIdx n fun v ↦
    frameS fr v && decide (frameLCard fr n v = 3) && decide (6 ≤ frameNbrs3Count adj fr n v)

/-- Bit-level least-index Case 2 branch vertex (`= n` when none exists). -/
def findCase2Bits (adj fr : List Bool) (n : ℕ) : ℕ :=
  firstIdx n fun v ↦
    frameS fr v && decide (frameLCard fr n v = 3) && decide (frameNbrs3Count adj fr n v = 5)

/-- Bit-level least-index Case 3 branch vertex (`= n` when none exists). -/
def findCase3Bits (adj fr : List Bool) (n : ℕ) : ℕ :=
  firstIdx n fun v ↦
    frameS fr v && decide (frameLCard fr n v = 3) && decide (frameNbrs3Count adj fr n v = 4) &&
      !(isTwinBridgeBits adj fr n v)

/-- Bit-level branch-vertex selector (`< n` if `some`, `= n` if `none`). -/
def pickBranchBits (adj fr : List Bool) (n : ℕ) : ℕ :=
  let v1 := findCase1Bits adj fr n
  if v1 < n then v1
  else
    let v2 := findCase2Bits adj fr n
    if v2 < n then v2
    else findCase3Bits adj fr n

theorem pickBranchBits_le (adj fr : List Bool) (n : ℕ) : pickBranchBits adj fr n ≤ n := by
  dsimp only [pickBranchBits]
  split_ifs
  · exact firstIdx_le _ _
  · exact firstIdx_le _ _
  · exact firstIdx_le _ _

theorem pickBranchBits_spec {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) :
    pickBranchBits adj fr n = match pickBranchVertex G S L with | some v => v.1 | none => n := by
  have h1 : findCase1Vertex G S L = if h : findCase1Bits adj fr n < n
      then some ⟨findCase1Bits adj fr n, h⟩ else none := by
    rw [findCase1Vertex_def]
    refine find?_finRange_eq_firstIdx _ _ fun v ↦ ?_
    simp only [hfr.frameS_eq v, frameLCard_eq hfr v, frameNbrs3Count_eq hadj hfr v,
      subNbrsSize3FinCount_eq]
  have h2 : findCase2Vertex G S L = if h : findCase2Bits adj fr n < n
      then some ⟨findCase2Bits adj fr n, h⟩ else none := by
    rw [findCase2Vertex_def]
    refine find?_finRange_eq_firstIdx _ _ fun v ↦ ?_
    simp only [hfr.frameS_eq v, frameLCard_eq hfr v, frameNbrs3Count_eq hadj hfr v,
      subNbrsSize3FinCount_eq]
  have h3 : findCase3Vertex G S L = if h : findCase3Bits adj fr n < n
      then some ⟨findCase3Bits adj fr n, h⟩ else none := by
    rw [findCase3Vertex_def]
    refine find?_finRange_eq_firstIdx _ _ fun v ↦ ?_
    have htb : isTwinBridgeBits adj fr n v.1 = isTwinBridgeBool G S L v := by
      cases hb1 : isTwinBridgeBits adj fr n v.1 <;> cases hb2 : isTwinBridgeBool G S L v
      · rfl
      · exfalso
        have ht := (isTwinBridgeBool_eq_true_iff G S L v).mp hb2
        have hf := (isTwinBridgeBits_eq_true_iff hadj hfr v).mpr ht
        rw [hb1] at hf; cases hf
      · exfalso
        have ht := (isTwinBridgeBits_eq_true_iff hadj hfr v).mp hb1
        have hf := (isTwinBridgeBool_eq_true_iff G S L v).mpr ht
        rw [hb2] at hf; cases hf
      · rfl
    simp only [hfr.frameS_eq v, frameLCard_eq hfr v, frameNbrs3Count_eq hadj hfr v,
      subNbrsSize3FinCount_eq, htb]
  rw [pickBranchVertex_def]
  dsimp only [pickBranchBits]
  by_cases hc1 : findCase1Bits adj fr n < n
  · simp only [hc1, ↓reduceIte, ↓reduceDIte] at h1 ⊢
    rw [h1]
  · simp only [hc1, ↓reduceIte, ↓reduceDIte] at h1 ⊢
    rw [h1]
    by_cases hc2 : findCase2Bits adj fr n < n
    · simp only [hc2, ↓reduceIte, ↓reduceDIte] at h2 ⊢
      rw [h2]
    · simp only [hc2, ↓reduceIte, ↓reduceDIte] at h2 ⊢
      rw [h2, h3]
      by_cases hc3 : findCase3Bits adj fr n < n
      · simp only [hc3, ↓reduceDIte]
      · simp only [hc3, ↓reduceDIte]
        exact (firstIdx_eq_self_iff _ _).mpr fun u hu ↦ by
          by_contra hne
          exact hc3 ((firstIdx_lt_iff _ _).mpr ⟨u, hu, Bool.eq_true_of_not_eq_false hne⟩)

/-- Bit-level frame for fixing vertex `v` to color `d` before post-simplification. -/
def rawChildBits (adj fr : List Bool) (n v d : ℕ) : List Bool :=
  mkFrameBits true n
    (fun x ↦ frameS fr x && decide (x ≠ v))
    (fun x c ↦ frameL fr n x c && !(adj.getD (v * n + x) false && decide (c = d)))

/-- Bit-level post-simplified child frame for branching `(v, d)`. -/
def branchChildBits (adj fr : List Bool) (n v d : ℕ) : List Bool :=
  postSimplifyBits adj n (rawChildBits adj fr n v d)

lemma findCase1Bits_def (adj fr : List Bool) (n : ℕ) :
    findCase1Bits adj fr n =
      firstIdx n fun v ↦
        frameS fr v && decide (frameLCard fr n v = 3) &&
          decide (6 ≤ frameNbrs3Count adj fr n v) := by
  rfl

lemma findCase2Bits_def (adj fr : List Bool) (n : ℕ) :
    findCase2Bits adj fr n =
      firstIdx n fun v ↦
        frameS fr v && decide (frameLCard fr n v = 3) &&
          decide (frameNbrs3Count adj fr n v = 5) := by
  rfl

lemma findCase3Bits_def (adj fr : List Bool) (n : ℕ) :
    findCase3Bits adj fr n =
      firstIdx n fun v ↦
        frameS fr v && decide (frameLCard fr n v = 3) &&
          decide (frameNbrs3Count adj fr n v = 4) && !(isTwinBridgeBits adj fr n v) := by
  rfl

lemma pickBranchBits_def (adj fr : List Bool) (n : ℕ) :
    pickBranchBits adj fr n =
      let v1 := findCase1Bits adj fr n
      if v1 < n then v1
      else
        let v2 := findCase2Bits adj fr n
        if v2 < n then v2
        else findCase3Bits adj fr n := by
  rfl

lemma rawChildBits_def (adj fr : List Bool) (n v d : ℕ) :
    rawChildBits adj fr n v d =
      mkFrameBits true n
        (fun x ↦ frameS fr x && decide (x ≠ v))
        (fun x c ↦ frameL fr n x c && !(adj.getD (v * n + x) false && decide (c = d))) := by
  rfl

lemma branchChildBits_def (adj fr : List Bool) (n v d : ℕ) :
    branchChildBits adj fr n v d = postSimplifyBits adj n (rawChildBits adj fr n v d) := by
  rfl

theorem rawChildBits_spec {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (v : Fin n) (d : Fin 3) :
    FrameBitsRel (some (S.erase v, colorUpdate G v d L)) (rawChildBits adj fr n v.1 d.1) := by
  dsimp only [rawChildBits]
  refine FrameBitsRel.of_some (length_mkFrameBits _ _ _ _)
    (getD_mkFrameBits_zero _ _ _ _) (fun x ↦ ?_) (fun x c ↦ ?_)
  · rw [getD_mkFrameBits_S _ _ _ _ x.2, hfr.frameS_eq x]
    by_cases hxv : x = v
    · subst hxv; simp
    · have hxv' : x.1 ≠ v.1 := fun h ↦ hxv (Fin.ext h)
      simp [hxv, hxv']
  · rw [getD_mkFrameBits_L _ _ _ _ x.2 c.2, hfr.frameL_eq x c, hadj.getD_eq v x]
    classical
    by_cases hadj_vx : G.Adj v x
    · rw [decideAdj_eq_true.mpr hadj_vx]
      by_cases hcd : c = d
      · subst hcd; simp [hadj_vx]
      · have hcd' : c.1 ≠ d.1 := fun h ↦ hcd (Fin.ext h)
        simp [hadj_vx, hcd, hcd']
    · rw [Bool.eq_false_iff.mpr (fun hd ↦ hadj_vx (decideAdj_eq_true.mp hd))]
      simp [hadj_vx]

theorem branchChildBits_spec {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (v : Fin n) (d : Fin 3) :
    FrameBitsRel (postSimplifyFin G (S.erase v) (colorUpdate G v d L))
      (branchChildBits adj fr n v.1 d.1) :=
  postSimplifyBits_spec hadj _ _ (rawChildBits_spec hadj hfr v d)

end BranchBits

/-! ### 3. Bit-Level Case 4 Partitioning, Mask Increments, and Leaf Bridge -/

section Case4Bits

/-- Single step of the bit-level twin-bridge seed construction `twinSeedBits`. -/
def twinSeedStepBits (q : ((List Bool × List Bool) × ℕ) × ℕ) (xBits : List Bool) : List Bool :=
  let adj := q.1.1.1
  let fr := q.1.1.2
  let n := q.1.2
  let v := q.2
  let cand := frameS fr v && isTwinBridgeBits adj fr n v
  let hasNbr := (List.range n).any fun a ↦ xBits.getD a false && adj.getD (a * n + v) false
  if cand && !hasNbr then
    let u₁ := firstIdx n fun w ↦ frameNbr adj fr n v w && decide (frameLCard fr n w ≤ 2)
    if u₁ < n then xBits.set u₁ true else xBits
  else xBits

/-- Bit-level deterministic twin-bridge seed `twinSeedFin G S L` built via `iterUnary`. -/
def twinSeedBits (adj fr : List Bool) (n : ℕ) : List Bool :=
  Computability.iterUnary (fun p ↦ twinSeedStepBits p.1 p.2)
    (fun p ↦ List.replicate p.2 false) ((adj, fr), n) n

lemma twinSeedStepBits_def (q : ((List Bool × List Bool) × ℕ) × ℕ) (xBits : List Bool) :
    twinSeedStepBits q xBits =
      let adj := q.1.1.1
      let fr := q.1.1.2
      let n := q.1.2
      let v := q.2
      let cand := frameS fr v && isTwinBridgeBits adj fr n v
      let hasNbr :=
        (List.range n).any fun a ↦ xBits.getD a false && adj.getD (a * n + v) false
      if cand && !hasNbr then
        let u₁ := firstIdx n fun w ↦ frameNbr adj fr n v w && decide (frameLCard fr n w ≤ 2)
        if u₁ < n then xBits.set u₁ true else xBits
      else xBits := by
  rfl

lemma twinSeedBits_def (adj fr : List Bool) (n : ℕ) :
    twinSeedBits adj fr n =
      Computability.iterUnary (fun p ↦ twinSeedStepBits p.1 p.2)
        (fun p ↦ List.replicate p.2 false) ((adj, fr), n) n := by
  rfl

theorem twinSeedBits_spec {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) :
    SetBitsRel (twinSeedFin G S L) (twinSeedBits adj fr n) := by
  classical
  let finStep : Finset (Fin n) → Fin n → Finset (Fin n) := fun X v ↦
    if (decide (v ∈ S) && isTwinBridgeBool G S L v) &&
        !((List.finRange n).any fun a ↦ decide (a ∈ X) && decideAdj G a v) then
      match (subNbrsLe2FinList G S L v).head? with
      | some u₁ => insert u₁ X
      | none => X
    else X
  have hstep : ∀ (X : Finset (Fin n)) (xBits : List Bool) (v : Fin n),
      SetBitsRel X xBits →
      SetBitsRel (finStep X v) (twinSeedStepBits (((adj, fr), n), v.1) xBits) := by
    intro X xBits v hx
    have htb : isTwinBridgeBits adj fr n v.1 = isTwinBridgeBool G S L v := by
      cases hb1 : isTwinBridgeBits adj fr n v.1 <;> cases hb2 : isTwinBridgeBool G S L v
      · rfl
      · exfalso
        have ht := (isTwinBridgeBool_eq_true_iff G S L v).mp hb2
        have hf := (isTwinBridgeBits_eq_true_iff hadj hfr v).mpr ht
        rw [hb1] at hf; cases hf
      · exfalso
        have ht := (isTwinBridgeBits_eq_true_iff hadj hfr v).mp hb1
        have hf := (isTwinBridgeBool_eq_true_iff G S L v).mpr ht
        rw [hb2] at hf; cases hf
      · rfl
    have hcand : (frameS fr v.1 && isTwinBridgeBits adj fr n v.1) =
        (decide (v ∈ S) && isTwinBridgeBool G S L v) := by
      rw [hfr.frameS_eq v, htb]
    have hnbr : ((List.range n).any fun a ↦ xBits.getD a false && adj.getD (a * n + v.1) false) =
        ((List.finRange n).any fun a ↦ decide (a ∈ X) && decideAdj G a v) := by
      have h1 : ∀ a : Fin n, (xBits.getD a.1 false && adj.getD (a.1 * n + v.1) false) =
          (decide (a ∈ X) && decideAdj G a v) := fun a ↦ by
        rw [hx.getD_eq a, hadj.getD_eq a v]
      cases hl : (List.range n).any (fun a ↦ xBits.getD a false && adj.getD (a * n + v.1) false) <;>
          cases hr : (List.finRange n).any (fun a ↦ decide (a ∈ X) && decideAdj G a v)
      · rfl
      · exfalso
        rcases List.any_eq_true.mp hr with ⟨a, _, ha⟩
        rw [← h1 a] at ha
        have hlt : (List.range n).any
            (fun a ↦ xBits.getD a false && adj.getD (a * n + v.1) false) = true :=
          List.any_eq_true.mpr ⟨a.1, List.mem_range.mpr a.2, ha⟩
        rw [hl] at hlt; cases hlt
      · exfalso
        rcases List.any_eq_true.mp hl with ⟨a, ha_rng, ha⟩
        let a' : Fin n := ⟨a, List.mem_range.mp ha_rng⟩
        rw [h1 a'] at ha
        have hrt : (List.finRange n).any
            (fun a ↦ decide (a ∈ X) && decideAdj G a v) = true :=
          List.any_eq_true.mpr ⟨a', List.mem_finRange a', ha⟩
        rw [hr] at hrt; cases hrt
      · rfl
    have hhead : (subNbrsLe2FinList G S L v).head? =
        if h : (firstIdx n fun w ↦ frameNbr adj fr n v.1 w && decide (frameLCard fr n w ≤ 2)) < n
        then some ⟨firstIdx n fun w ↦
            frameNbr adj fr n v.1 w && decide (frameLCard fr n w ≤ 2), h⟩
        else none := by
      rw [subNbrsLe2FinList_def, list_head?_filter]
      refine find?_finRange_eq_firstIdx _ _ fun w ↦ ?_
      rw [frameNbr_eq hadj hfr v w, frameLCard_eq hfr w]
      refine bool_eq_of_iff ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, mem_subNeighbors, decideAdj_eq_true,
        and_assoc]
    dsimp only [finStep, twinSeedStepBits]
    rw [hcand, hnbr, hhead]
    by_cases hcond : ((decide (v ∈ S) && isTwinBridgeBool G S L v) &&
        !((List.finRange n).any fun a ↦ decide (a ∈ X) && decideAdj G a v)) = true
    · simp only [hcond, ↓reduceIte]
      by_cases hlt :
          (firstIdx n fun w ↦ frameNbr adj fr n v.1 w && decide (frameLCard fr n w ≤ 2)) < n
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
        exact setBitsRel_insert hx _
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
        exact hx
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact hx
  have hprefix : ∀ k ≤ n, SetBitsRel
      (((List.finRange n).take k).foldl finStep ∅)
      (Computability.iterUnary (fun p ↦ twinSeedStepBits p.1 p.2)
        (fun p ↦ List.replicate p.2 false) ((adj, fr), n) k) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, Computability.iterUnary_zero]
      exact setBitsRel_empty n
    | succ k ih =>
      have hk_len : k < (List.finRange n).length := by simp; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hk_len, List.getElem_finRange,
        Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Computability.iterUnary_succ]
      exact hstep _ _ ⟨k, by omega⟩ (ih (by omega))
  have hfinal := hprefix n le_rfl
  rw [List.take_of_length_le (by simp)] at hfinal
  rw [twinSeedFin_def]
  exact hfinal

/-- Bit-level check for `v ∈ Y(X)` (size-3 vertex in `S` adjacent to some `a ∈ X`). -/
def isSize3NbrOfSetBits (adj fr xBits : List Bool) (n v : ℕ) : Bool :=
  frameS fr v && decide (frameLCard fr n v = 3) &&
    (List.range n).any fun a ↦ xBits.getD a false && adj.getD (a * n + v) false

/-- Bit-level greedy Case 4 eligibility check for vertex `a`. -/
def greedyAddOkBits (adj fr xBits : List Bool) (n a : ℕ) : Bool :=
  frameS fr a && decide (frameLCard fr n a = 2) && !(xBits.getD a false) &&
    decide (2 ≤ ((List.range n).filter fun v ↦
      frameS fr v && decide (frameLCard fr n v = 3) && adj.getD (a * n + v) false &&
        !(isSize3NbrOfSetBits adj fr xBits n v)).length)

/-- Single step of the bit-level greedy Case 4 extension `greedyExtendBits`. -/
def greedyStepBits (q : ((List Bool × List Bool) × ℕ) × ℕ) (xBits : List Bool) : List Bool :=
  let adj := q.1.1.1
  let fr := q.1.1.2
  let n := q.1.2
  let a := q.2
  if greedyAddOkBits adj fr xBits n a then xBits.set a true else xBits

/-- Bit-level greedy Case 4 partition `X₁ = greedyExtendFin G S L` via `iterUnary`. -/
def greedyExtendBits (adj fr : List Bool) (n : ℕ) : List Bool :=
  Computability.iterUnary (fun p ↦ greedyStepBits p.1 p.2)
    (fun p ↦ twinSeedBits p.1.1 p.1.2 p.2) ((adj, fr), n) n

lemma isSize3NbrOfSetBits_def (adj fr xBits : List Bool) (n v : ℕ) :
    isSize3NbrOfSetBits adj fr xBits n v =
      (frameS fr v && decide (frameLCard fr n v = 3) &&
        (List.range n).any fun a ↦ xBits.getD a false && adj.getD (a * n + v) false) := by
  rfl

lemma greedyAddOkBits_def (adj fr xBits : List Bool) (n a : ℕ) :
    greedyAddOkBits adj fr xBits n a =
      (frameS fr a && decide (frameLCard fr n a = 2) && !(xBits.getD a false) &&
        decide (2 ≤ ((List.range n).filter fun v ↦
          frameS fr v && decide (frameLCard fr n v = 3) && adj.getD (a * n + v) false &&
            !(isSize3NbrOfSetBits adj fr xBits n v)).length)) := by
  rfl

lemma greedyStepBits_def (q : ((List Bool × List Bool) × ℕ) × ℕ) (xBits : List Bool) :
    greedyStepBits q xBits =
      let adj := q.1.1.1
      let fr := q.1.1.2
      let n := q.1.2
      let a := q.2
      if greedyAddOkBits adj fr xBits n a then xBits.set a true else xBits := by
  rfl

lemma greedyExtendBits_def (adj fr : List Bool) (n : ℕ) :
    greedyExtendBits adj fr n =
      Computability.iterUnary (fun p ↦ greedyStepBits p.1 p.2)
        (fun p ↦ twinSeedBits p.1.1 p.1.2 p.2) ((adj, fr), n) n := by
  rfl

theorem greedyExtendBits_spec {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) :
    SetBitsRel (greedyExtendFin G S L) (greedyExtendBits adj fr n) := by
  classical
  let is3Fin : Finset (Fin n) → Fin n → Bool := fun X v ↦
    decide (v ∈ S) && decide ((L v).card = 3) &&
      (List.finRange n).any fun a ↦ decide (a ∈ X) && decideAdj G a v
  let addOkFin : Finset (Fin n) → Fin n → Bool := fun X a ↦
    decide (a ∈ S) && decide ((L a).card = 2) && !(decide (a ∈ X)) &&
      decide (2 ≤ ((List.finRange n).filter fun v ↦
        decide (v ∈ S) && decide ((L v).card = 3) && decideAdj G a v && !(is3Fin X v)).length)
  let finStep : Finset (Fin n) → Fin n → Finset (Fin n) := fun X a ↦
    if addOkFin X a then insert a X else X
  have hstep : ∀ (X : Finset (Fin n)) (xBits : List Bool) (a : Fin n),
      SetBitsRel X xBits →
      SetBitsRel (finStep X a) (greedyStepBits (((adj, fr), n), a.1) xBits) := by
    intro X xBits a hx
    have his3 : ∀ v : Fin n, isSize3NbrOfSetBits adj fr xBits n v.1 = is3Fin X v := fun v ↦ by
      dsimp only [isSize3NbrOfSetBits, is3Fin]
      rw [hfr.frameS_eq v, frameLCard_eq hfr v]
      have h1 : ∀ a' : Fin n, (xBits.getD a'.1 false && adj.getD (a'.1 * n + v.1) false) =
          (decide (a' ∈ X) && decideAdj G a' v) := fun a' ↦ by
        rw [hx.getD_eq a', hadj.getD_eq a' v]
      have hany : ((List.range n).any fun a' ↦
            xBits.getD a' false && adj.getD (a' * n + v.1) false) =
          ((List.finRange n).any fun a' ↦ decide (a' ∈ X) && decideAdj G a' v) := by
        cases hl : (List.range n).any
            (fun a' ↦ xBits.getD a' false && adj.getD (a' * n + v.1) false) <;>
            cases hr : (List.finRange n).any (fun a' ↦ decide (a' ∈ X) && decideAdj G a' v)
        · rfl
        · exfalso; rcases List.any_eq_true.mp hr with ⟨a', _, ha'⟩
          rw [← h1 a'] at ha'
          have hlt : (List.range n).any
              (fun a'' ↦ xBits.getD a'' false && adj.getD (a'' * n + v.1) false) = true :=
            List.any_eq_true.mpr ⟨a'.1, List.mem_range.mpr a'.2, ha'⟩
          rw [hl] at hlt; cases hlt
        · exfalso; rcases List.any_eq_true.mp hl with ⟨a', ha'_rng, ha'⟩
          let a'' : Fin n := ⟨a', List.mem_range.mp ha'_rng⟩
          rw [h1 a''] at ha'
          have hrt : (List.finRange n).any
              (fun a''' ↦ decide (a''' ∈ X) && decideAdj G a''' v) = true :=
            List.any_eq_true.mpr ⟨a'', List.mem_finRange a'', ha'⟩
          rw [hr] at hrt; cases hrt
        · rfl
      rw [hany]
    have hcnt : ((List.range n).filter fun v ↦
          frameS fr v && decide (frameLCard fr n v = 3) && adj.getD (a.1 * n + v) false &&
            !(isSize3NbrOfSetBits adj fr xBits n v)).length =
        ((List.finRange n).filter fun v ↦
          decide (v ∈ S) && decide ((L v).card = 3) && decideAdj G a v &&
            !(is3Fin X v)).length := by
      have hmap : (List.finRange n).map Fin.val = List.range n :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rw [← hmap, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun v _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hfr.frameS_eq v, frameLCard_eq hfr v, hadj.getD_eq a v, his3 v]
    have hok : greedyAddOkBits adj fr xBits n a.1 = addOkFin X a := by
      dsimp only [greedyAddOkBits, addOkFin]
      rw [hfr.frameS_eq a, frameLCard_eq hfr a, hx.getD_eq a, hcnt]
    dsimp only [finStep, greedyStepBits]
    rw [hok]
    by_cases hc : addOkFin X a = true
    · simp only [hc, ↓reduceIte]; exact setBitsRel_insert hx a
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hx
  have hprefix : ∀ k ≤ n, SetBitsRel
      (((List.finRange n).take k).foldl finStep (twinSeedFin G S L))
      (Computability.iterUnary (fun p ↦ greedyStepBits p.1 p.2)
        (fun p ↦ twinSeedBits p.1.1 p.1.2 p.2) ((adj, fr), n) k) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, Computability.iterUnary_zero]
      exact twinSeedBits_spec hadj hfr
    | succ k ih =>
      have hk_len : k < (List.finRange n).length := by simp; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hk_len, List.getElem_finRange,
        Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Computability.iterUnary_succ]
      exact hstep _ _ ⟨k, by omega⟩ (ih (by omega))
  have hfinal := hprefix n le_rfl
  rw [List.take_of_length_le (by simp)] at hfinal
  rw [greedyExtendFin_def]
  exact hfinal

/-- Bit-level `Y₁` set in `case4PartitionFin`. -/
def case4Y1Bits (adj fr x1Bits : List Bool) (n : ℕ) : List Bool :=
  (List.range n).map fun v ↦
    frameS fr v && decide (frameLCard fr n v = 3) &&
      (List.range n).any fun a ↦ x1Bits.getD a false && adj.getD (a * n + v) false

/-- Bit-level `Y₂` set in `case4PartitionFin`. -/
def case4Y2Bits (fr y1Bits : List Bool) (n : ℕ) : List Bool :=
  (List.range n).map fun v ↦
    frameS fr v && decide (frameLCard fr n v = 3) && !(y1Bits.getD v false)

lemma case4Y1Bits_def (adj fr x1Bits : List Bool) (n : ℕ) :
    case4Y1Bits adj fr x1Bits n =
      (List.range n).map fun v ↦
        frameS fr v && decide (frameLCard fr n v = 3) &&
          (List.range n).any fun a ↦ x1Bits.getD a false && adj.getD (a * n + v) false := by
  rfl

lemma case4Y2Bits_def (fr y1Bits : List Bool) (n : ℕ) :
    case4Y2Bits fr y1Bits n =
      (List.range n).map fun v ↦
        frameS fr v && decide (frameLCard fr n v = 3) && !(y1Bits.getD v false) := by
  rfl

theorem case4Y1Bits_spec {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr x1Bits : List Bool} (hfr : FrameBitsRel (some (S, L)) fr)
    (hx1 : SetBitsRel (case4PartitionFin G S L).1 x1Bits) :
    SetBitsRel (case4PartitionFin G S L).2.2.1 (case4Y1Bits adj fr x1Bits n) := by
  refine SetBitsRel.of_spec (by simp [case4Y1Bits]) fun v ↦ ?_
  dsimp only [case4Y1Bits]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.2,
    Option.map_some, Option.getD_some, hfr.frameS_eq v, frameLCard_eq hfr v]
  have h1 : ∀ a : Fin n, (x1Bits.getD a.1 false && adj.getD (a.1 * n + v.1) false) =
      (decide (a ∈ (case4PartitionFin G S L).1) && decideAdj G a v) := fun a ↦ by
    rw [hx1.getD_eq a, hadj.getD_eq a v]
  have hany : ((List.range n).any fun a ↦ x1Bits.getD a false && adj.getD (a * n + v.1) false) =
      ((List.finRange n).any fun a ↦ decide (a ∈ (case4PartitionFin G S L).1) &&
        decideAdj G a v) := by
    cases hl : (List.range n).any (fun a ↦ x1Bits.getD a false && adj.getD (a * n + v.1) false) <;>
        cases hr : (List.finRange n).any
          (fun a ↦ decide (a ∈ (case4PartitionFin G S L).1) && decideAdj G a v)
    · rfl
    · exfalso; rcases List.any_eq_true.mp hr with ⟨a, _, ha⟩
      rw [← h1 a] at ha
      have hlt : (List.range n).any
          (fun b ↦ x1Bits.getD b false && adj.getD (b * n + v.1) false) = true :=
        List.any_eq_true.mpr ⟨a.1, List.mem_range.mpr a.2, ha⟩
      rw [hl] at hlt; cases hlt
    · exfalso; rcases List.any_eq_true.mp hl with ⟨a, ha_rng, ha⟩
      let a' : Fin n := ⟨a, List.mem_range.mp ha_rng⟩
      rw [h1 a'] at ha
      have hrt : (List.finRange n).any
          (fun b ↦ decide (b ∈ (case4PartitionFin G S L).1) && decideAdj G b v) = true :=
        List.any_eq_true.mpr ⟨a', List.mem_finRange a', ha⟩
      rw [hr] at hrt; cases hrt
    · rfl
  have hY1_eq : (case4PartitionFin G S L).2.2.1 = (subListSizeFinset S L 3).filter fun w ↦
      (List.finRange n).any fun a ↦
        decide (a ∈ (case4PartitionFin G S L).1) && decideAdj G a w := by
    conv_lhs => rw [case4PartitionFin_def]
    conv_rhs => rw [case4PartitionFin_def]
  rw [hany, hY1_eq]
  simp only [Finset.mem_filter, mem_subListSizeFinset, Bool.decide_and, Bool.decide_eq_true]

theorem case4Y2Bits_spec {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    {L : Fin n → Finset (Fin 3)} {fr y1Bits : List Bool} (hfr : FrameBitsRel (some (S, L)) fr)
    (hy1 : SetBitsRel (case4PartitionFin G S L).2.2.1 y1Bits) :
    SetBitsRel (case4PartitionFin G S L).2.2.2 (case4Y2Bits fr y1Bits n) := by
  refine SetBitsRel.of_spec (by simp [case4Y2Bits]) fun v ↦ ?_
  dsimp only [case4Y2Bits]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.2,
    Option.map_some, Option.getD_some, hfr.frameS_eq v, frameLCard_eq hfr v, hy1.getD_eq v]
  have hY2_eq : (case4PartitionFin G S L).2.2.2 =
      subListSizeFinset S L 3 \ (case4PartitionFin G S L).2.2.1 := by
    conv_lhs => rw [case4PartitionFin_def]
    conv_rhs => rw [case4PartitionFin_def]
  rw [hY2_eq]
  simp only [Finset.mem_sdiff, mem_subListSizeFinset, Bool.decide_and, decide_not]

/-- Bit-level `rankInSet A v`: number of set elements strictly below `v`. -/
def rankInSetBits (setBits : List Bool) (v : ℕ) : ℕ :=
  ((List.range v).filter fun b ↦ setBits.getD b false).length

lemma rankInSetBits_def (setBits : List Bool) (v : ℕ) :
    rankInSetBits setBits v = ((List.range v).filter fun b ↦ setBits.getD b false).length := by
  rfl

private lemma filter_range_lt_eq (sBits : List Bool) {k n : ℕ} (hk : k ≤ n) :
    (List.range k).filter (fun b ↦ sBits.getD b false) =
      (List.range n).filter fun b ↦ sBits.getD b false && decide (b < k) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      have hm : ¬ m < k := by omega
      simp only [hm, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
      exact ih (by omega)
    · refine List.filter_congr fun b hb ↦ ?_
      rw [decide_eq_true (List.mem_range.mp hb), Bool.and_true]

theorem rankInSetBits_eq {n : ℕ} {A : Finset (Fin n)} {sBits : List Bool} (hs : SetBitsRel A sBits)
    (v : Fin n) : rankInSetBits sBits v.1 = rankInSet A v := by
  rw [rankInSet_def]
  dsimp only [rankInSetBits]
  rw [filter_range_lt_eq sBits v.2.le]
  have hmap : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hmap, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun b _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hs.getD_eq b]
  simp only [Bool.decide_and]

/-- Bit-level deterministic color selector matching `pickTwoColor (L v) b`. -/
def pickTwoColorBits (lBits : List Bool) (v : ℕ) (b : Bool) : ℕ :=
  if b then (if lBits.getD (v * 3 + 2) false then 2 else 1)
  else (if lBits.getD (v * 3) false then 0 else 1)

lemma pickTwoColorBits_def (lBits : List Bool) (v : ℕ) (b : Bool) :
    pickTwoColorBits lBits v b =
      (if b then (if lBits.getD (v * 3 + 2) false then 2 else 1)
      else (if lBits.getD (v * 3) false then 0 else 1)) := by
  rfl

theorem pickTwoColorBits_eq {n : ℕ} {L : Fin n → Finset (Fin 3)} {lBits : List Bool}
    (hl : ListBitsRel L lBits) (v : Fin n) (b : Bool) :
    pickTwoColorBits lBits v.1 b = (pickTwoColor (L v) b).1 := by
  rw [pickTwoColor_def]
  dsimp only [pickTwoColorBits]
  have h0 : lBits.getD (v.1 * 3) false = decide ((0 : Fin 3) ∈ L v) := by
    simpa using hl.getD_eq v 0
  have h2 : lBits.getD (v.1 * 3 + 2) false = decide ((2 : Fin 3) ∈ L v) := hl.getD_eq v 2
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
    by_cases h : (0 : Fin 3) ∈ L v <;> simp [h]
  · simp only [↓reduceIte, h2]
    by_cases h : (2 : Fin 3) ∈ L v <;> simp [h]

/-- Fixed-width `(n + 1)`-bit binary encoding relation `MaskBitsRel n m mBits` for `m : ℕ`. -/
def MaskBitsRel (n m : ℕ) (mBits : List Bool) : Prop :=
  mBits.length = n + 1 ∧ ∀ j ≤ n, mBits.getD j false = m.testBit j

theorem MaskBitsRel.length_eq {n m : ℕ} {mBits : List Bool} (hm : MaskBitsRel n m mBits) :
    mBits.length = n + 1 :=
  hm.1

theorem MaskBitsRel.getD_eq {n m : ℕ} {mBits : List Bool} (hm : MaskBitsRel n m mBits)
    {j : ℕ} (hj : j ≤ n) : mBits.getD j false = m.testBit j :=
  hm.2 j hj

theorem MaskBitsRel.of_spec {n m : ℕ} {mBits : List Bool} (hlen : mBits.length = n + 1)
    (hget : ∀ j ≤ n, mBits.getD j false = m.testBit j) : MaskBitsRel n m mBits :=
  ⟨hlen, hget⟩

theorem MaskBitsRel.zero (n : ℕ) : MaskBitsRel n 0 (List.replicate (n + 1) false) :=
  MaskBitsRel.of_spec List.length_replicate fun j hj ↦ by
    have h : (List.replicate (n + 1) false)[j]? = some false := by
      simp [Nat.lt_succ_of_le hj]
    rw [List.getD_eq_getElem?_getD, h]
    simp

/-- Bit-level binary increment `mBits ↦ m + 1` on fixed-width `(n + 1)`-bit masks. -/
def incMaskBits (mBits : List Bool) : List Bool :=
  let len := mBits.length
  let z := firstIdx len fun j ↦ !(mBits.getD j false)
  (List.range len).map fun j ↦
    if j < z then false else if j = z then true else mBits.getD j false

lemma incMaskBits_def (mBits : List Bool) :
    incMaskBits mBits =
      let len := mBits.length
      let z := firstIdx len fun j ↦ !(mBits.getD j false)
      (List.range len).map fun j ↦
        if j < z then false else if j = z then true else mBits.getD j false := by
  rfl

private lemma testBit_add_one_of_even {m j : ℕ} (hm : m % 2 = 0) (hj : 1 ≤ j) :
    (m + 1).testBit j = m.testBit j := by
  cases j with
  | zero => omega
  | succ k =>
    rw [Nat.testBit_succ, Nat.testBit_succ, show (m + 1) / 2 = m / 2 by omega]

private lemma testBit_add_one_succ_of_odd {m k : ℕ} (hm : m % 2 = 1) :
    (m + 1).testBit (k + 1) = (m / 2 + 1).testBit k := by
  rw [Nat.testBit_succ, show (m + 1) / 2 = m / 2 + 1 by omega]

private lemma firstIdx_succ_of_head_false (k : ℕ) (P : ℕ → Bool) (h0 : P 0 = false) :
    firstIdx (k + 1) P = firstIdx k (fun j ↦ P (j + 1)) + 1 := by
  have h1 := firstIdx_eq_find? (k + 1) P
  have h2 := firstIdx_eq_find? k (fun j ↦ P (j + 1))
  have hrng : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    cases i with
    | zero => simp
    | succ i => simp
  have hfind : (List.range (k + 1)).find? P =
      ((List.range k).find? fun j ↦ P (j + 1)).map (· + 1) := by
    rw [hrng, List.find?_cons, h0]
    dsimp only
    have hmap : ∀ xs : List ℕ,
        (xs.map (· + 1)).find? P = (xs.find? fun j ↦ P (j + 1)).map (· + 1) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons, List.find?_cons]
        cases P (a + 1) <;> simp [ih]
    exact hmap (List.range k)
  rw [h1, h2] at hfind
  by_cases ha : firstIdx (k + 1) P < k + 1 <;>
    by_cases hb : firstIdx k (fun j ↦ P (j + 1)) < k
  · simp only [ha, hb, ↓reduceIte, Option.map_some, Option.some.injEq] at hfind
    exact hfind
  · simp only [ha, hb, ↓reduceIte, Option.map_none] at hfind
    cases hfind
  · simp only [ha, hb, ↓reduceIte, Option.map_some] at hfind
    cases hfind
  · have hle1 := firstIdx_le (k + 1) P
    have hle2 := firstIdx_le k (fun j ↦ P (j + 1))
    omega

theorem MaskBitsRel.inc {n m : ℕ} {mBits : List Bool} (hm_lt : m + 1 < 2 ^ (n + 1))
    (hm : MaskBitsRel n m mBits) : MaskBitsRel n (m + 1) (incMaskBits mBits) := by
  induction n generalizing m mBits with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    have h0 : mBits.getD 0 false = false := by simpa using hm.getD_eq le_rfl
    have hnot0 : (!(mBits.getD 0 false)) = true := by rw [h0]; rfl
    have hz : firstIdx mBits.length (fun j ↦ !(mBits.getD j false)) = 0 := by
      rw [hm.length_eq]
      exact Nat.le_zero.mp (firstIdx_le_of_lt (by omega) hnot0)
    refine MaskBitsRel.of_spec (by simp [incMaskBits, hm.length_eq]) fun j hj ↦ ?_
    obtain rfl : j = 0 := by omega
    dsimp only [incMaskBits]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by rw [hm.length_eq]; omega : 0 < mBits.length),
      Option.map_some, Option.getD_some, hz]
    rfl
  | succ n ih =>
    have hm_bits_len : mBits.length = n + 2 := hm.length_eq
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · have h0 : mBits.getD 0 false = false := by
        simpa [Nat.testBit_zero, hm0] using hm.getD_eq (Nat.zero_le _)
      have hnot0 : (!(mBits.getD 0 false)) = true := by rw [h0]; rfl
      have hz : firstIdx mBits.length (fun j ↦ !(mBits.getD j false)) = 0 := by
        rw [hm_bits_len]
        exact Nat.le_zero.mp (firstIdx_le_of_lt (by omega) hnot0)
      refine MaskBitsRel.of_spec (by simp [incMaskBits, hm_bits_len]) fun j hj ↦ ?_
      have hj_len : j < mBits.length := by omega
      dsimp only [incMaskBits]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj_len,
        Option.map_some, Option.getD_some, hz]
      cases j with
      | zero => simp [Nat.testBit_zero, show (m + 1) % 2 = 1 by omega]
      | succ k =>
        simp only [Nat.not_lt_zero, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        rw [hm.getD_eq hj, testBit_add_one_of_even hm0 (by omega)]
    · have h0 : mBits.getD 0 false = true := by
        simpa [Nat.testBit_zero, hm1] using hm.getD_eq (Nat.zero_le _)
      have hnot0 : (!(mBits.getD 0 false)) = false := by rw [h0]; rfl
      let tailBits := mBits.tail
      have htail_len : tailBits.length = n + 1 := by simp [tailBits, hm_bits_len]
      have htail_get : ∀ k ≤ n, tailBits.getD k false = mBits.getD (k + 1) false := fun k _ ↦ by
        cases mBits with
        | nil => simp at hm_bits_len
        | cons b bs => rfl
      have htail_rel : MaskBitsRel n (m / 2) tailBits :=
        MaskBitsRel.of_spec htail_len fun k hk ↦ by
          rw [htail_get k hk, hm.getD_eq (by omega), Nat.testBit_succ]
      have hm_div_lt : m / 2 + 1 < 2 ^ (n + 1) := by
        rw [pow_succ] at hm_lt; omega
      have hrec := ih hm_div_lt htail_rel
      have hz : firstIdx mBits.length (fun j ↦ !(mBits.getD j false)) =
          firstIdx tailBits.length (fun k ↦ !(tailBits.getD k false)) + 1 := by
        rw [hm_bits_len, htail_len, firstIdx_succ_of_head_false (n + 1)
          (fun j ↦ !(mBits.getD j false)) hnot0]
        congr 1
        refine congrArg (firstIdx (n + 1)) (funext fun k ↦ ?_)
        by_cases hk : k ≤ n
        · rw [htail_get k hk]
        · have hk1 : tailBits.length ≤ k := by omega
          have hk2 : mBits.length ≤ k + 1 := by omega
          have h1 : tailBits.getD k false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk1, Option.getD_none]
          have h2 : mBits.getD (k + 1) false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk2, Option.getD_none]
          rw [h1, h2]
      refine MaskBitsRel.of_spec (by simp [incMaskBits, hm_bits_len]) fun j hj ↦ ?_
      have hj_len : j < mBits.length := by omega
      dsimp only [incMaskBits]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj_len,
        Option.map_some, Option.getD_some, hz]
      cases j with
      | zero =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero, show (m + 1) % 2 = 0 by omega]
        decide
      | succ k =>
        have hk_le : k ≤ n := by omega
        have hk_lt : k < tailBits.length := by omega
        have hrec_k := hrec.getD_eq hk_le
        dsimp only [incMaskBits] at hrec_k
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk_lt,
          Option.map_some, Option.getD_some] at hrec_k
        rw [testBit_add_one_succ_of_odd hm1, ← hrec_k, ← htail_get k hk_le]
        simp only [Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

theorem maskBits_lt_two_pow_iff {n m K : ℕ} {mBits : List Bool} (hK : K ≤ n) (hmK : m ≤ 2 ^ K)
    (hm : MaskBitsRel n m mBits) : (!(mBits.getD K false)) = true ↔ m < 2 ^ K := by
  rw [Bool.not_eq_true', hm.getD_eq hK]
  exact (lt_two_pow_iff_testBit_eq_false hmK).symm

/-- Bit-level padded 2-list assignment matching
`encodeFinListBits (padTwoList c.S (assignOfMask G c))`. -/
def padTwoListBits (adj sBits lBits x1Bits y1Bits y2Bits mBits : List Bool) (n : ℕ) : List Bool :=
  let x1Count := ((List.range n).filter fun a ↦ x1Bits.getD a false).length
  (List.range (3 * n)).map fun idx ↦
    let x := idx / 3
    let c := idx % 3
    if !(sBits.getD x false) then decide (c = 0)
    else if x1Bits.getD x false then
      decide (c = pickTwoColorBits lBits x (mBits.getD (rankInSetBits x1Bits x) false))
    else if y1Bits.getD x false then
      lBits.getD (x * 3 + c) false && !((List.range n).any fun a ↦
        x1Bits.getD a false && adj.getD (a * n + x) false &&
          decide (c = pickTwoColorBits lBits a (mBits.getD (rankInSetBits x1Bits a) false)))
    else if y2Bits.getD x false then
      lBits.getD (x * 3 + c) false &&
        (mBits.getD (x1Count + rankInSetBits y2Bits x) false == decide (c = 0))
    else lBits.getD (x * 3 + c) false

lemma padTwoListBits_def (adj sBits lBits x1Bits y1Bits y2Bits mBits : List Bool) (n : ℕ) :
    padTwoListBits adj sBits lBits x1Bits y1Bits y2Bits mBits n =
      let x1Count := ((List.range n).filter fun a ↦ x1Bits.getD a false).length
      (List.range (3 * n)).map fun idx ↦
        let x := idx / 3
        let c := idx % 3
        if !(sBits.getD x false) then decide (c = 0)
        else if x1Bits.getD x false then
          decide (c = pickTwoColorBits lBits x (mBits.getD (rankInSetBits x1Bits x) false))
        else if y1Bits.getD x false then
          lBits.getD (x * 3 + c) false && !((List.range n).any fun a ↦
            x1Bits.getD a false && adj.getD (a * n + x) false &&
              decide (c = pickTwoColorBits lBits a
                (mBits.getD (rankInSetBits x1Bits a) false)))
        else if y2Bits.getD x false then
          lBits.getD (x * 3 + c) false &&
            (mBits.getD (x1Count + rankInSetBits y2Bits x) false == decide (c = 0))
        else lBits.getD (x * 3 + c) false := by
  rfl

theorem padTwoListBits_eq {n : ℕ} {G : SimpleGraph (Fin n)} {adj sBits lBits x1Bits y1Bits
    y2Bits mBits : List Bool} (c : Case4Cursor n) (hadj : AdjBitsRel G adj)
    (hS : SetBitsRel c.S sBits) (hL : ListBitsRel c.L lBits)
    (hX1 : SetBitsRel c.X₁ x1Bits) (hY1 : SetBitsRel c.Y₁ y1Bits)
    (hY2 : SetBitsRel c.Y₂ y2Bits) (hm : MaskBitsRel n c.mask mBits)
    (hX1_card : c.X₁.card + c.Y₂.card ≤ n) :
    padTwoListBits adj sBits lBits x1Bits y1Bits y2Bits mBits n =
      encodeFinListBits (padTwoList c.S (assignOfMask G c)) := by
  have hx1_cnt : ((List.range n).filter fun a ↦ x1Bits.getD a false).length = c.X₁.card :=
    hX1.card_eq
  refine List.ext_getElem (by simp [padTwoListBits, length_encodeFinListBits]; ring)
    fun idx h1 h2 ↦ ?_
  have hlt : idx < 3 * n := by simpa [padTwoListBits] using h1
  let x : Fin n := ⟨idx / 3, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
  let col : Fin 3 := ⟨idx % 3, Nat.mod_lt idx (by decide)⟩
  have hidx_eq : x.1 * 3 + col.1 = idx := by dsimp only [x, col]; omega
  have hR := getD_encodeFinListBits (padTwoList c.S (assignOfMask G c)) x col
  rw [hidx_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hR
  rw [hR, ← Option.some_inj, ← List.getElem?_eq_getElem h1]
  dsimp only [padTwoListBits]
  rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq]
  change (if !(sBits.getD x.1 false) then decide (col.1 = 0) else
    if x1Bits.getD x.1 false then
      decide (col.1 = pickTwoColorBits lBits x.1 (mBits.getD (rankInSetBits x1Bits x.1) false))
    else if y1Bits.getD x.1 false then
      lBits.getD (x.1 * 3 + col.1) false && !((List.range n).any fun a ↦
        x1Bits.getD a false && adj.getD (a * n + x.1) false &&
          decide (col.1 = pickTwoColorBits lBits a (mBits.getD (rankInSetBits x1Bits a) false)))
    else if y2Bits.getD x.1 false then
      lBits.getD (x.1 * 3 + col.1) false &&
        (mBits.getD (((List.range n).filter fun a ↦ x1Bits.getD a false).length +
          rankInSetBits y2Bits x.1) false == decide (col.1 = 0))
    else lBits.getD (x.1 * 3 + col.1) false) = decide (col ∈ padTwoList c.S (assignOfMask G c) x)
  rw [hS.getD_eq x, hX1.getD_eq x, hY1.getD_eq x, hY2.getD_eq x, hx1_cnt, hL.getD_eq x col]
  by_cases hxS : x ∈ c.S
  · simp only [hxS, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, padTwoList_of_mem]
    rw [assignOfMask_def]
    by_cases hx1 : x ∈ c.X₁
    · have hr : rankInSet c.X₁ x ≤ n := (rankInSet_lt hx1).le.trans (by omega)
      simp only [hx1, decide_true, ↓reduceIte, case4SubList_of_mem_left, rankInSetBits_eq hX1 x,
        hm.getD_eq hr, pickTwoColorBits_eq hL x, Finset.mem_singleton]
      exact decide_eq_decide.mpr Fin.ext_iff.symm
    · simp only [hx1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hy1 : x ∈ c.Y₁
      · simp only [hy1, decide_true, ↓reduceIte]
        rw [case4SubList_of_mem_mid hx1 hy1]
        classical
        have hany : ((List.range n).any fun a ↦
              x1Bits.getD a false && adj.getD (a * n + x.1) false &&
                decide (col.1 = pickTwoColorBits lBits a
                  (mBits.getD (rankInSetBits x1Bits a) false))) =
            decide (∃ a ∈ c.X₁, G.Adj x a ∧
              pickTwoColor (c.L a) (c.mask.testBit (rankInSet c.X₁ a)) = col) := by
          cases hl : (List.range n).any (fun a ↦
              x1Bits.getD a false && adj.getD (a * n + x.1) false &&
                decide (col.1 = pickTwoColorBits lBits a
                  (mBits.getD (rankInSetBits x1Bits a) false))) <;>
              cases hr : decide (∃ a ∈ c.X₁, G.Adj x a ∧
                pickTwoColor (c.L a) (c.mask.testBit (rankInSet c.X₁ a)) = col)
          · rfl
          · exfalso
            rcases of_decide_eq_true hr with ⟨a, haX1, hax, hcol⟩
            have har : rankInSet c.X₁ a ≤ n := (rankInSet_lt haX1).le.trans (by omega)
            have hmem : a.1 ∈ List.range n := List.mem_range.mpr a.2
            have hp : x1Bits.getD a.1 false && adj.getD (a.1 * n + x.1) false &&
                decide (col.1 = pickTwoColorBits lBits a.1
                  (mBits.getD (rankInSetBits x1Bits a.1) false)) = true := by
              rw [hX1.getD_eq a, hadj.getD_eq a x, rankInSetBits_eq hX1 a, hm.getD_eq har,
                pickTwoColorBits_eq hL a]
              simp [haX1, hax.symm, hcol]
            have hlt_any : ((List.range n).any fun a ↦
                x1Bits.getD a false && adj.getD (a * n + x.1) false &&
                decide (col.1 = pickTwoColorBits lBits a
                  (mBits.getD (rankInSetBits x1Bits a) false))) = true :=
              List.any_eq_true.mpr ⟨a.1, hmem, hp⟩
            rw [hl] at hlt_any; cases hlt_any
          · exfalso
            rcases List.any_eq_true.mp hl with ⟨a, ha_rng, hp⟩
            let a' : Fin n := ⟨a, List.mem_range.mp ha_rng⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
            rcases hp with ⟨⟨haX1, hax⟩, hcol⟩
            rw [hX1.getD_eq a', decide_eq_true_eq] at haX1
            rw [hadj.getD_eq a' x, decideAdj_eq_true] at hax
            have har : rankInSet c.X₁ a' ≤ n := (rankInSet_lt haX1).le.trans (by omega)
            rw [rankInSetBits_eq hX1 a', hm.getD_eq har, pickTwoColorBits_eq hL a'] at hcol
            have hex : ∃ a ∈ c.X₁, G.Adj x a ∧
                pickTwoColor (c.L a) (c.mask.testBit (rankInSet c.X₁ a)) = col :=
              ⟨a', haX1, hax.symm, Fin.ext hcol.symm⟩
            have hd : decide (∃ a ∈ c.X₁, G.Adj x a ∧
                pickTwoColor (c.L a) (c.mask.testBit (rankInSet c.X₁ a)) = col) = true :=
              decide_eq_true hex
            rw [hr] at hd; cases hd
          · rfl
        rw [hany]
        by_cases hLcol : col ∈ c.L x
        · by_cases hex : ∃ a ∈ c.X₁, G.Adj x a ∧
              pickTwoColor (c.L a) (c.mask.testBit (rankInSet c.X₁ a)) = col
          · simp only [hLcol, decide_true, hex, Bool.not_true, Bool.and_false]
            symm
            rw [decide_eq_false_iff_not]
            intro hmem
            rcases Finset.mem_sdiff.mp hmem with ⟨_, hnot⟩
            apply hnot
            rcases hex with ⟨a, haX1, hax, hcol⟩
            exact Finset.mem_image.mpr ⟨a, mem_subNeighbors.mpr ⟨haX1, hax⟩, hcol⟩
          · simp only [hLcol, decide_true, hex, decide_false, Bool.not_false, Bool.and_true]
            symm
            rw [decide_eq_true_iff]
            refine Finset.mem_sdiff.mpr ⟨hLcol, fun himg ↦ hex ?_⟩
            rcases Finset.mem_image.mp himg with ⟨a, haN, hcol⟩
            rcases mem_subNeighbors.mp haN with ⟨haX1, hax⟩
            exact ⟨a, haX1, hax, hcol⟩
        · simp only [hLcol, decide_false, Bool.false_and]
          symm
          rw [decide_eq_false_iff_not]
          exact fun hmem ↦ hLcol (Finset.mem_sdiff.mp hmem).1
      · simp only [hy1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hy2 : x ∈ c.Y₂
        · have hr : c.X₁.card + rankInSet c.Y₂ x ≤ n := by
            have := rankInSet_lt hy2; omega
          simp only [hy2, decide_true, ↓reduceIte, rankInSetBits_eq hY2 x, hm.getD_eq hr]
          rw [case4SubList_of_mem_right hx1 hy1 hy2]
          cases c.mask.testBit (c.X₁.card + rankInSet c.Y₂ x) <;>
            by_cases hLcol : col ∈ c.L x <;> by_cases hc0 : col = 0 <;>
            simp [hLcol, hc0]
        · simp only [hy2, decide_false, Bool.false_eq_true, ↓reduceIte,
            case4SubList_of_notMem hx1 hy1 hy2]
  · simp only [hxS, decide_false, Bool.not_false, ↓reduceIte]
    rw [padTwoList_of_notMem hxS]
    by_cases hc0 : col = 0
    · simp [hc0]
    · have hval : col.1 ≠ 0 := fun h ↦ hc0 (Fin.ext h)
      simp [hc0, hval]

/-- Bit-level masked adjacency graph matching `encodeFinGraph ⟨n, maskGraph G c.S⟩`. -/
def maskAdjBits (adj sBits : List Bool) (n : ℕ) : List Bool :=
  (List.range (n * n)).map fun idx ↦
    let u := idx / n
    let v := idx % n
    sBits.getD u false && sBits.getD v false && adj.getD idx false

lemma maskAdjBits_def (adj sBits : List Bool) (n : ℕ) :
    maskAdjBits adj sBits n =
      (List.range (n * n)).map fun idx ↦
        let u := idx / n
        let v := idx % n
        sBits.getD u false && sBits.getD v false && adj.getD idx false := by
  rfl

theorem maskAdjBits_eq {n : ℕ} {G : SimpleGraph (Fin n)} {adj sBits : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} (hS : SetBitsRel S sBits) :
    maskAdjBits adj sBits n = encodeFinGraph ⟨n, maskGraph G S⟩ := by
  refine List.ext_getElem (by simp [maskAdjBits, length_encodeFinGraph]) fun idx h1 h2 ↦ ?_
  have hlt : idx < n * n := by simpa [maskAdjBits] using h1
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; simp at hlt
  let u : Fin n := ⟨idx / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr (by rwa [mul_comm])⟩
  let v : Fin n := ⟨idx % n, Nat.mod_lt idx hn_pos⟩
  have hidx_eq : u.1 * n + v.1 = idx := by
    dsimp only [u, v]; rw [mul_comm]; exact Nat.div_add_mod idx n
  have hR := getD_encodeFinGraph ⟨n, maskGraph G S⟩ u v
  rw [hidx_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hR
  rw [hR, ← Option.some_inj, ← List.getElem?_eq_getElem h1]
  dsimp only [maskAdjBits]
  rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq]
  change (sBits.getD u.1 false && sBits.getD v.1 false && adj.getD idx false) = _
  rw [hS.getD_eq u, hS.getD_eq v, ← hidx_eq, hadj.getD_eq u v]
  classical
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · by_cases huv : G.Adj u v
    · simp [hu, hv, huv, decideAdj_eq_true, maskGraph_adj]
    · simp [hu, hv, huv, maskGraph_adj,
        Bool.eq_false_iff.mpr fun hd ↦ huv (decideAdj_eq_true.mp hd)]
  · simp [hu, hv, maskGraph_adj]
  · simp [hu, hv, maskGraph_adj]
  · simp [hu, hv, maskGraph_adj]

end Case4Bits

end Papers.arxiv_2104_06547
