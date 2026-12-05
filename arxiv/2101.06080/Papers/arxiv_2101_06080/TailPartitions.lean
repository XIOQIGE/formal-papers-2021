module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Vershik, N. Tsilevich, "Ergodicity and
   totality of partitions associated with the RSK correspondence", arXiv:2101.06080,
   https://arxiv.org/abs/2101.06080. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06080.Defs
public import Papers.arxiv_2101_06080.HigherRowFlush
public import Papers.arxiv_2101_06080.Youngization

/-!
# Young Tail Partitions, Theorem 1, and General Partition Refinements

Formalization of Lemma 3 (Section 4.2), Theorem 1 (Section 3), and the general
partition-refinement corollary (Section 4.2, lines 269–273) of A. M. Vershik and N. V. Tsilevich,
*Ergodicity and totality of partitions associated with the RSK correspondence* (`arXiv:2101.06080`),
proved entirely under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.06080».rskP_map_of_strictMono`,
  `Papers.«arxiv-2101.06080».rskShape_map_of_strictMono`,
  `Papers.«arxiv-2101.06080».rowCount_map_of_strictMono`,
  `Papers.«arxiv-2101.06080».rskP_eq_of_getD_zero_and_tail`:
  Order-embedding invariance and row-0/tail reconstruction of RSK insertion tableaux.
* `Papers.«arxiv-2101.06080».infBumpSeq`,
  `Papers.«arxiv-2101.06080».map_succ_initSeg_infBumpSeq`,
  `Papers.«arxiv-2101.06080».succ_infBumpSeq_of_bump`,
  `Papers.«arxiv-2101.06080».exists_length_bumpOnce_eq`,
  `Papers.«arxiv-2101.06080».infBumpSeq_mem_flushingSet`:
  Infinite bumped sequence on `Fin k` and closure of `flushingSet` under row-0 bumping.
* `Papers.«arxiv-2101.06080».youngTailRel_of_rskP_eq_and_wordTail_eq`:
  Pointwise converse direction of Lemma 3.
* `Papers.«arxiv-2101.06080».lemma_tails_on_flushingSet`:
  Lemma 3 on `flushingSet k`.
* `Papers.«arxiv-2101.06080».theorem_part`:
  Theorem 1 describing both Young cylinder classes and Young tail classes (mod 0).
* `Papers.«arxiv-2101.06080».general_partition_refinements`:
  Corollary giving `\bar{ξ}_n ≺ σ_n`, `ζ_n ≺ \bar{η}_n` (mod 0), and `τ_n ≺ ζ_n`.

## Source correspondence

* Section 3 (Theorem 1, lines 119–128): `theorem_part`.
* Section 4.2 (Lemma 3, lines 257–267): `youngTailRel_of_rskP_eq_and_wordTail_eq`,
  `lemma_tails_on_flushingSet`.
* Section 4.2 (Corollary, lines 269–273): `general_partition_refinements`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2101_06080

open MeasureTheory

/-! ### Order-preserving RSK identities and prefix-stream helpers -/

private lemma getD_zero_eq_headD {α : Type*} (L : List (List α)) :
    L.getD 0 [] = L.headD [] := by
  cases L <;> rfl

private lemma getD_zero_rskP_sortedLE {α : Type*} [LinearOrder α] (w : List α) :
    ((rskP w).getD 0 []).SortedLE := by
  have htab := isTableauRows_rskP w
  cases hp : rskP w with
  | nil =>
    simpa using List.sortedLE_iff_pairwise.mpr (List.Pairwise.nil (R := fun x1 x2 : α ↦ x1 ≤ x2))
  | cons row rows =>
    rw [hp] at htab
    simpa using (List.isTableauRows_cons.mp htab).2.1

private lemma getD_zero_rskP_append_singleton {α : Type*} [LinearOrder α] (w : List α) (a : α) :
    (rskP (w ++ [a])).getD 0 [] = (TauCeti.rowBump a ((rskP w).getD 0 [])).1 := by
  rw [getD_zero_eq_headD, getD_zero_eq_headD, rskP_append_singleton, TauCeti.headD_rowInsert]

private lemma list_eq_of_perm_sortedLE {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h1 : l₁.SortedLE) (h2 : l₂.SortedLE) (hp : l₁.Perm l₂) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ hle hge ↦ le_antisymm hle hge) h1.pairwise h2.pairwise

private lemma getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {m : ℕ}
    (hm₁ : m < l₁.length) (hm₂ : m < l₂.length) : l₁[m]'hm₁ = l₂[m]'hm₂ := by
  subst h; rfl

/-- Two RSK insertion tableaux with the same row `0` and the same remaining rows are equal. -/
lemma rskP_eq_of_getD_zero_and_tail {α : Type*} [LinearOrder α] {w₁ w₂ : List α}
    (h0 : (rskP w₁).getD 0 [] = (rskP w₂).getD 0 [])
    (ht : (rskP w₁).tail = (rskP w₂).tail) : rskP w₁ = rskP w₂ := by
  have htab1 := isTableauRows_rskP w₁
  have htab2 := isTableauRows_rskP w₂
  cases h1 : rskP w₁ with
  | nil =>
    cases h2 : rskP w₂ with
    | nil => rfl
    | cons r₂ rs₂ =>
      rw [h1, h2] at h0
      simp only [List.getD_nil, List.getD_cons_zero] at h0
      rw [h2] at htab2
      exact absurd h0.symm (List.isTableauRows_cons.mp htab2).1
  | cons r₁ rs₁ =>
    cases h2 : rskP w₂ with
    | nil =>
      rw [h1, h2] at h0
      simp only [List.getD_cons_zero, List.getD_nil] at h0
      rw [h1] at htab1
      exact absurd h0 (List.isTableauRows_cons.mp htab1).1
    | cons r₂ rs₂ =>
      rw [h1, h2] at h0 ht
      simp only [List.getD_cons_zero] at h0
      simp only [List.tail_cons] at ht
      rw [h0, ht]

private lemma rowBump_map_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (a : α) (row : List α) :
    TauCeti.rowBump (f a) (row.map f) =
      ((TauCeti.rowBump a row).1.map f, (TauCeti.rowBump a row).2.map f) := by
  induction row with
  | nil => simp [TauCeti.rowBump_nil]
  | cons y ys ih =>
    rw [List.map_cons, TauCeti.rowBump_cons, TauCeti.rowBump_cons]
    by_cases hay : a < y
    · have hfay : f a < f y := hf hay
      simp [hay, hfay]
    · have hnfay : ¬ f a < f y := fun h ↦ hay (hf.lt_iff_lt.mp h)
      simp [hay, hnfay, ih]

private lemma rowInsert_map_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (a : α) (rows : List (List α)) :
    TauCeti.rowInsert (f a) (rows.map (List.map f)) =
      (TauCeti.rowInsert a rows).map (List.map f) := by
  induction rows generalizing a with
  | nil => simp [TauCeti.rowInsert_nil]
  | cons row rest ih =>
    rw [List.map_cons]
    have hb := rowBump_map_of_strictMono hf a row
    cases h2 : (TauCeti.rowBump a row).2 with
    | none =>
      have h2' : (TauCeti.rowBump (f a) (row.map f)).2 = none := by rw [hb, h2]; rfl
      rw [TauCeti.rowInsert_cons_of_eq_none _ h2', TauCeti.rowInsert_cons_of_eq_none _ h2,
        List.map_cons, congrArg Prod.fst hb]
    | some y =>
      have h2' : (TauCeti.rowBump (f a) (row.map f)).2 = some (f y) := by rw [hb, h2]; rfl
      rw [TauCeti.rowInsert_cons_of_eq_some _ h2', TauCeti.rowInsert_cons_of_eq_some _ h2,
        List.map_cons, congrArg Prod.fst hb, ih y]

/-- RSK insertion tableau commutes with applying any strictly monotone map to the word. -/
lemma rskP_map_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (w : List α) :
    rskP (w.map f) = (rskP w).map (List.map f) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    rw [List.map_append, List.map_singleton, rskP_append_singleton, rskP_append_singleton, ih,
      rowInsert_map_of_strictMono hf]

private lemma getD_map_list {α β : Type*} (f : α → β) (rows : List (List α)) (r : ℕ) :
    (rows.map (List.map f)).getD r [] = (rows.getD r []).map f := by
  induction rows generalizing r with
  | nil => simp
  | cons row rest ih =>
    cases r with
    | zero => simp
    | succ r => simpa using ih r

/-- RSK shape is invariant under applying any strictly monotone map to the word. -/
lemma rskShape_map_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (w : List α) :
    rskShape (w.map f) = rskShape w := by
  apply YoungDiagram.rowLen_injective
  funext r
  rw [rowLen_rskShape, rowLen_rskShape, rskP_map_of_strictMono hf, getD_map_list, List.length_map]

/-- Row letter multiplicities are preserved under applying any strictly monotone map. -/
lemma rowCount_map_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (r : ℕ) (ℓ : α) (w : List α) :
    rowCount r (f ℓ) (w.map f) = rowCount r ℓ w := by
  rw [rowCount_def, rowCount_def, rskP_map_of_strictMono hf, getD_map_list,
    List.count_map_of_injective _ _ hf.injective]

private lemma length_bumpOnce_add_rowLen_zero {α : Type*} [LinearOrder α] (w : List α) :
    (bumpOnce w).length + (rskShape w).rowLen 0 = w.length := by
  have h1 : (rskP w).flatten.length = w.length := (flatten_rskP_perm w).length_eq
  have h2 : (rskP (bumpOnce w)).flatten.length = (bumpOnce w).length :=
    (flatten_rskP_perm (bumpOnce w)).length_eq
  rw [rowLen_rskShape, ← h1, ← h2, rskP_bumpOnce]
  cases rskP w with
  | nil => simp
  | cons row rows => simp [List.flatten_cons, add_comm]

private lemma pos_of_mem_bumpOnce {k : ℕ} {w : List (Fin (k + 1))} {b : Fin (k + 1)}
    (hb : b ∈ bumpOnce w) : 0 < b.val := by
  induction w using List.reverseRecOn with
  | nil => simp at hb
  | append_singleton u a ih =>
    rw [bumpOnce_append_singleton, List.mem_append] at hb
    rcases hb with hbu | hba
    · exact ih hbu
    · cases hopt : (TauCeti.rowBump a ((rskP u).headD [])).2 with
      | none =>
        rw [hopt] at hba
        simp at hba
      | some y =>
        rw [hopt, Option.toList_some, List.mem_singleton] at hba
        subst hba
        have hlt := Fin.lt_def.mp (TauCeti.lt_of_rowBump_snd_eq_some hopt)
        exact lt_of_le_of_lt (Nat.zero_le a.val) hlt

private lemma prefix_of_step {α : Type*} {L : ℕ → List α}
    (hstep : ∀ n, L (n + 1) = L n ∨ ∃ b, L (n + 1) = L n ++ [b]) {m n : ℕ} (hmn : m ≤ n) :
    L m <+: L n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    rcases hstep n with heq | ⟨b, hb⟩
    · rwa [heq]
    · rw [hb]; exact ih.trans (List.prefix_append _ _)

private noncomputable def infStreamOfPrefix {α : Type*} [Inhabited α] (L : ℕ → List α)
    (m : ℕ) : α := by
  classical
  exact if h : ∃ N, m < (L N).length then (L (Nat.find h))[m]'(Nat.find_spec h) else default

private lemma initSeg_infStreamOfPrefix {α : Type*} [Inhabited α] {L : ℕ → List α}
    (hpref : ∀ m n, m ≤ n → L m <+: L n) (N : ℕ) :
    initSeg (infStreamOfPrefix L) (L N).length = L N := by
  classical
  apply List.ext_getElem (length_initSeg _ _)
  intro m hm hm'
  rw [getElem_initSeg]
  have hex : ∃ K, m < (L K).length := ⟨N, hm'⟩
  have hdef : infStreamOfPrefix L m = (L (Nat.find hex))[m]'(Nat.find_spec hex) := by
    simp [infStreamOfPrefix, hex]
  rw [hdef]
  set K := Nat.find hex
  have hK : m < (L K).length := Nat.find_spec hex
  rcases le_total K N with hKN | hNK
  · exact List.IsPrefix.getElem (hpref K N hKN) hK
  · exact (List.IsPrefix.getElem (hpref N K hNK) hm').symm

private lemma exists_length_eq_of_step_unbounded {α : Type*} {L : ℕ → List α}
    (hstep : ∀ n, L (n + 1) = L n ∨ ∃ b, L (n + 1) = L n ++ [b])
    (hunb : ∀ M, ∃ N, M ≤ (L N).length) {n M : ℕ} (hM : (L n).length ≤ M) :
    ∃ N ≥ n, (L N).length = M := by
  classical
  have hex : ∃ N, n ≤ N ∧ M ≤ (L N).length := by
    rcases hunb M with ⟨N, hN⟩
    refine ⟨max n N, le_max_left _ _, ?_⟩
    exact le_trans hN (prefix_of_step hstep (le_max_right n N)).length_le
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_⟩
  have hN := Nat.find_spec hex
  by_cases hEq : Nat.find hex = n
  · rw [hEq] at hN ⊢; omega
  · have hpos : 0 < Nat.find hex := by omega
    have hlt := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have hprev_lt : (L (Nat.find hex - 1)).length < M := by omega
    have hsucc : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rcases hstep (Nat.find hex - 1) with heq | ⟨b, hb⟩
    · rw [hsucc] at heq; rw [heq] at hN; omega
    · rw [hsucc] at hb
      have hlen : (L (Nat.find hex)).length = (L (Nat.find hex - 1)).length + 1 := by
        rw [hb]; simp
      omega

/-! ### Converse of Lemma 3 -/

/-- Pointwise converse direction of Lemma 3: equal RSK insertion tableaux `P([x]_n)` and
equal `(n + 1)`-tails imply `youngTailRel n x y`. -/
theorem youngTailRel_of_rskP_eq_and_wordTail_eq {α : Type*} [LinearOrder α]
    {x y : ℕ → α} {n : ℕ} (hP : rskP (initSeg x n) = rskP (initSeg y n))
    (htail : wordTail x n = wordTail y n) : youngTailRel n x y := by
  have hP_all : ∀ N ≥ n, rskP (initSeg x N) = rskP (initSeg y N) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact hP
    | succ N hN ih =>
      rw [initSeg_succ, initSeg_succ, rskP_append_singleton, rskP_append_singleton, ih,
        wordTail_eq_iff.mp htail N hN]
  rw [youngTailRel_iff]
  intro N hN
  apply YoungDiagram.rowLen_injective
  funext r
  rw [rowLen_rskShape, rowLen_rskShape, hP_all N hN]

/-! ### Infinite bumped sequence and closure of `flushingSet` -/

private def predFin {k : ℕ} (hk : 0 < k) (a : Fin (k + 1)) : Fin k :=
  ⟨a.val - 1, by omega⟩

private lemma succ_predFin {k : ℕ} (hk : 0 < k) {a : Fin (k + 1)} (ha : 0 < a.val) :
    Fin.succ (predFin hk a) = a := by
  apply Fin.ext
  simp only [Fin.val_succ, predFin]
  omega

private lemma predFin_succ {k : ℕ} (hk : 0 < k) (a : Fin k) :
    predFin hk (Fin.succ a) = a := by
  apply Fin.ext
  simp [predFin]

private def bumpListPred {k : ℕ} (hk : 0 < k) (x : ℕ → Fin (k + 1)) (N : ℕ) : List (Fin k) :=
  (bumpOnce (initSeg x N)).map (predFin hk)

private lemma bumpOnce_initSeg_step {α : Type*} [LinearOrder α] (x : ℕ → α) (n : ℕ) :
    bumpOnce (initSeg x (n + 1)) = bumpOnce (initSeg x n) ∨
      ∃ b, bumpOnce (initSeg x (n + 1)) = bumpOnce (initSeg x n) ++ [b] := by
  rw [initSeg_succ]
  simpa using bumpedWords_append_singleton_step 1 (initSeg x n) (x n)

private lemma bumpListPred_step {k : ℕ} (hk : 0 < k) (x : ℕ → Fin (k + 1)) (n : ℕ) :
    bumpListPred hk x (n + 1) = bumpListPred hk x n ∨
      ∃ b, bumpListPred hk x (n + 1) = bumpListPred hk x n ++ [b] := by
  simp only [bumpListPred, initSeg_succ, bumpOnce_append_singleton, List.map_append]
  cases (TauCeti.rowBump (x n) ((rskP (initSeg x n)).headD [])).2 with
  | none => exact Or.inl (by simp)
  | some y => exact Or.inr ⟨predFin hk y, by simp⟩

private lemma map_succ_bumpListPred {k : ℕ} (hk : 0 < k) (x : ℕ → Fin (k + 1)) (N : ℕ) :
    (bumpListPred hk x N).map Fin.succ = bumpOnce (initSeg x N) := by
  apply List.ext_getElem (by simp [bumpListPred])
  intro i hi hi'
  simp only [bumpListPred, List.getElem_map]
  exact succ_predFin hk (pos_of_mem_bumpOnce (List.getElem_mem hi'))

/-- The infinite sequence of elements bumped out of row `0` of `P([x]_N)`, shifted down by `1` to
take values in `Fin k`. -/
noncomputable def infBumpSeq {k : ℕ} (hk : 0 < k) (x : ℕ → Fin (k + 1)) : ℕ → Fin k :=
  let _ : Inhabited (Fin k) := ⟨⟨0, hk⟩⟩
  infStreamOfPrefix (bumpListPred hk x)

private lemma initSeg_infBumpSeq {k : ℕ} (hk : 0 < k) (x : ℕ → Fin (k + 1)) (N : ℕ) :
    initSeg (infBumpSeq hk x) (bumpOnce (initSeg x N)).length = bumpListPred hk x N := by
  let _ : Inhabited (Fin k) := ⟨⟨0, hk⟩⟩
  have hlen : (bumpListPred hk x N).length = (bumpOnce (initSeg x N)).length := by
    simp [bumpListPred]
  rw [← hlen]
  exact initSeg_infStreamOfPrefix (fun m n hmn ↦ prefix_of_step (bumpListPred_step hk x) hmn) N

/-- Mapping `Fin.succ` over the `(bumpOnce [x]_N).length`-prefix of `infBumpSeq hk x` recovers
`bumpOnce (initSeg x N)`. -/
lemma map_succ_initSeg_infBumpSeq {k : ℕ} (hk : 0 < k) (x : ℕ → Fin (k + 1)) (N : ℕ) :
    (initSeg (infBumpSeq hk x) (bumpOnce (initSeg x N)).length).map Fin.succ =
      bumpOnce (initSeg x N) := by
  rw [initSeg_infBumpSeq, map_succ_bumpListPred]

/-- If `x` bumps `b` out of row `0` at step `j` when `m` bumps have occurred so far, then
`Fin.succ (infBumpSeq hk x m) = b`. -/
lemma succ_infBumpSeq_of_bump {k : ℕ} (hk : 0 < k) (x : ℕ → Fin (k + 1)) {j m : ℕ}
    {b : Fin (k + 1)} (hlm : (bumpOnce (initSeg x j)).length = m)
    (hopt : (TauCeti.rowBump (x j) ((rskP (initSeg x j)).headD [])).2 = some b) :
    Fin.succ (infBumpSeq hk x m) = b := by
  have hstep : bumpOnce (initSeg x (j + 1)) = bumpOnce (initSeg x j) ++ [b] := by
    rw [initSeg_succ, bumpOnce_append_singleton, hopt, Option.toList_some]
  have hm_lt : m < (bumpOnce (initSeg x (j + 1))).length := by
    rw [hstep, List.length_append, List.length_singleton]; omega
  have h1 : ((initSeg (infBumpSeq hk x) (bumpOnce (initSeg x (j + 1))).length).map Fin.succ)[m]'
      (by rw [List.length_map, length_initSeg]; exact hm_lt) =
      Fin.succ (infBumpSeq hk x m) := by
    rw [List.getElem_map, getElem_initSeg]
  have h2 := getElem_eq_of_list_eq (map_succ_initSeg_infBumpSeq hk x (j + 1))
    (by rw [List.length_map, length_initSeg]; exact hm_lt) hm_lt
  have h3 := getElem_eq_of_list_eq hstep hm_lt
    (by rw [List.length_append, List.length_singleton]; omega)
  rw [List.getElem_append_right hlm.le] at h3
  simp only [hlm, Nat.sub_self, List.getElem_cons_zero] at h3
  exact h1.symm.trans (h2.trans h3)

private lemma count_initSeg_mono {α : Type*} [DecidableEq α] (x : ℕ → α) (a : α) {m n : ℕ}
    (hmn : m ≤ n) : (initSeg x m).count a ≤ (initSeg x n).count a := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [initSeg_succ, List.count_append]
    exact le_trans ih (Nat.le_add_right _ _)

private lemma exists_bumpOnce_count_gt {k : ℕ} {x : ℕ → Fin (k + 1)}
    (hx : x ∈ flushingSet (k + 1)) {a : Fin (k + 1)} (ha : 0 < a.val) (q : ℕ) :
    ∃ N₁ N₂, q ≤ N₁ ∧ N₁ ≤ N₂ ∧
      (bumpOnce (initSeg x N₁)).count a < (bumpOnce (initSeg x N₂)).count a := by
  rw [mem_flushingSet_iff] at hx
  rcases hx.1 0 (Nat.zero_lt_succ k) a ha q with ⟨N₁, hqN₁, hzero1⟩
  rcases hx.2 a N₁ with ⟨N_hit, hN₁_hit, hx_hit⟩
  rcases hx.1 0 (Nat.zero_lt_succ k) a ha (N_hit + 1) with ⟨N₂, hhit_N₂, hzero2⟩
  refine ⟨N₁, N₂, hqN₁, le_trans hN₁_hit (Nat.le_of_succ_le hhit_N₂), ?_⟩
  have hc1 := count_bumpedWords_add_sum_rowCount 1 a (initSeg x N₁)
  have hc2 := count_bumpedWords_add_sum_rowCount 1 a (initSeg x N₂)
  simp only [bumpedWords_succ, bumpedWords_zero, Finset.range_one, Finset.sum_singleton] at hc1 hc2
  have hle1 : (initSeg x N₁).count a + 1 ≤ (initSeg x (N_hit + 1)).count a := by
    have h1 := count_initSeg_mono x a hN₁_hit
    rw [initSeg_succ, List.count_append, hx_hit, List.count_singleton_self]
    omega
  have hle2 := count_initSeg_mono x a hhit_N₂
  omega

private lemma bumpListPred_unbounded {k : ℕ} (hk : 0 < k) {x : ℕ → Fin (k + 1)}
    (hx : x ∈ flushingSet (k + 1)) (M : ℕ) :
    ∃ N, M ≤ (bumpListPred hk x N).length := by
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    rcases ih with ⟨N₀, hN₀⟩
    set a : Fin (k + 1) := ⟨1, by omega⟩
    rcases exists_bumpOnce_count_gt hx (by simp [a] : 0 < a.val) N₀ with ⟨N₁, N₂, h01, h12, hlt⟩
    refine ⟨N₂, ?_⟩
    have hpref01 : bumpListPred hk x N₀ <+: bumpListPred hk x N₁ :=
      prefix_of_step (bumpListPred_step hk x) h01
    have hpref12 : bumpOnce (initSeg x N₁) <+: bumpOnce (initSeg x N₂) :=
      prefix_of_step (L := fun n ↦ bumpOnce (initSeg x n)) (bumpOnce_initSeg_step x) h12
    rcases hpref12 with ⟨rest, hrest⟩
    have hrest_pos : 0 < rest.length := by
      have hc : (bumpOnce (initSeg x N₂)).count a =
          (bumpOnce (initSeg x N₁)).count a + rest.count a := by
        rw [← hrest, List.count_append]
      exact lt_of_lt_of_le (show 0 < rest.count a by omega) List.count_le_length
    have hlen12 : (bumpListPred hk x N₁).length < (bumpListPred hk x N₂).length := by
      simp only [bumpListPred, List.length_map, ← hrest, List.length_append]
      omega
    have hlen01 := hpref01.length_le
    omega

/-- For `x ∈ flushingSet (k + 1)`, every bump count `M ≥ (bumpOnce [x]_n).length` is achieved at
some time `N ≥ n`. -/
lemma exists_length_bumpOnce_eq {k : ℕ} (hk : 0 < k) {x : ℕ → Fin (k + 1)}
    (hx : x ∈ flushingSet (k + 1)) {n M : ℕ} (hM : (bumpOnce (initSeg x n)).length ≤ M) :
    ∃ N ≥ n, (bumpOnce (initSeg x N)).length = M := by
  have hM' : (bumpListPred hk x n).length ≤ M := by simpa [bumpListPred] using hM
  rcases exists_length_eq_of_step_unbounded (bumpListPred_step hk x)
    (bumpListPred_unbounded hk hx) hM' with ⟨N, hnN, hMN⟩
  exact ⟨N, hnN, by simpa [bumpListPred] using hMN⟩

/-- Closure of `flushingSet` under passing to the infinite row-0 bumped sequence. -/
lemma infBumpSeq_mem_flushingSet {k : ℕ} (hk : 0 < k) {x : ℕ → Fin (k + 1)}
    (hx : x ∈ flushingSet (k + 1)) : infBumpSeq hk x ∈ flushingSet k := by
  rw [mem_flushingSet_iff]
  refine ⟨fun r hr ℓ hrℓ q ↦ ?_, fun a q ↦ ?_⟩
  · rcases bumpListPred_unbounded hk hx q with ⟨Q, hQ⟩
    rcases (mem_flushingSet_iff.mp hx).1 (r + 1) (by omega) (Fin.succ ℓ)
      (by simpa using Nat.succ_lt_succ hrℓ) Q with ⟨N, hQN, hrc⟩
    have hlen_le := (prefix_of_step (bumpListPred_step hk x) hQN).length_le
    refine ⟨(bumpOnce (initSeg x N)).length, ?_, ?_⟩
    · simp only [bumpListPred, List.length_map] at hQ hlen_le; omega
    · rw [← rowCount_map_of_strictMono Fin.strictMono_succ r ℓ, map_succ_initSeg_infBumpSeq,
        rowCount_def, rskP_bumpOnce]
      have hget : ((rskP (initSeg x N)).tail.getD r []) = (rskP (initSeg x N)).getD (r + 1) [] := by
        cases rskP (initSeg x N) <;> simp
      rw [hget, ← rowCount_def]
      exact hrc
  · rcases bumpListPred_unbounded hk hx q with ⟨Q, hQ⟩
    rcases exists_bumpOnce_count_gt hx (by simp : 0 < (Fin.succ a).val) Q with
      ⟨N₁, N₂, hQ1, h12, hlt⟩
    have hpref : bumpOnce (initSeg x N₁) <+: bumpOnce (initSeg x N₂) :=
      prefix_of_step (L := fun n ↦ bumpOnce (initSeg x n)) (bumpOnce_initSeg_step x) h12
    rcases hpref with ⟨rest, hrest⟩
    have hmem : Fin.succ a ∈ rest := by
      have hc : (bumpOnce (initSeg x N₂)).count (Fin.succ a) =
          (bumpOnce (initSeg x N₁)).count (Fin.succ a) + rest.count (Fin.succ a) := by
        rw [← hrest, List.count_append]
      exact List.count_pos_iff.mp (by omega)
    rcases List.getElem_of_mem hmem with ⟨j, hj, hj_eq⟩
    set m := (bumpOnce (initSeg x N₁)).length + j
    have hm_lt : m < (bumpOnce (initSeg x N₂)).length := by
      rw [← hrest, List.length_append]; omega
    have hq_le : q ≤ m := by
      have hlenQ1 := (prefix_of_step (bumpListPred_step hk x) hQ1).length_le
      simp only [bumpListPred, List.length_map] at hQ hlenQ1
      omega
    refine ⟨m, hq_le, Fin.succ_injective k ?_⟩
    have h1 : ((initSeg (infBumpSeq hk x) (bumpOnce (initSeg x N₂)).length).map Fin.succ)[m]'
        (by rw [List.length_map, length_initSeg]; exact hm_lt) =
        Fin.succ (infBumpSeq hk x m) := by
      rw [List.getElem_map, getElem_initSeg]
    have h2 := getElem_eq_of_list_eq (map_succ_initSeg_infBumpSeq hk x N₂)
      (by rw [List.length_map, length_initSeg]; exact hm_lt) hm_lt
    have h3 := getElem_eq_of_list_eq hrest.symm hm_lt (by rw [hrest]; exact hm_lt)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at h3
    simp only [m, Nat.add_sub_cancel_left] at h3
    exact h1.symm.trans (h2.trans (h3.trans hj_eq))

/-! ### Infinite filtered sequence (discarding the top letter) -/

private def castPred {k : ℕ} (hk : 0 < k) (a : Fin (k + 1)) : Fin k :=
  if h : a.val < k then ⟨a.val, h⟩ else ⟨0, hk⟩

private lemma castSucc_castPred {k : ℕ} (hk : 0 < k) {a : Fin (k + 1)}
    (ha : a ≤ ⟨k - 1, by omega⟩) : Fin.castSucc (castPred hk a) = a := by
  have hlt : a.val < k := by
    have : a.val ≤ k - 1 := ha
    omega
  apply Fin.ext
  simp [castPred, hlt]

private def filterListLt {k : ℕ} (hk : 0 < k) (x : ℕ → Fin (k + 1)) (N : ℕ) : List (Fin k) :=
  (filterLe ⟨k - 1, by omega⟩ (initSeg x N)).map (castPred hk)

private lemma filterListLt_step {k : ℕ} (hk : 0 < k) (x : ℕ → Fin (k + 1)) (n : ℕ) :
    filterListLt hk x (n + 1) = filterListLt hk x n ∨
      ∃ b, filterListLt hk x (n + 1) = filterListLt hk x n ++ [b] := by
  simp only [filterListLt, initSeg_succ, filterLe_append_singleton]
  split_ifs
  · exact Or.inr ⟨castPred hk (x n), by simp⟩
  · exact Or.inl rfl

private lemma map_castSucc_filterListLt {k : ℕ} (hk : 0 < k) (x : ℕ → Fin (k + 1)) (N : ℕ) :
    (filterListLt hk x N).map Fin.castSucc = filterLe ⟨k - 1, by omega⟩ (initSeg x N) := by
  apply List.ext_getElem (by simp [filterListLt])
  intro i hi hi'
  simp only [filterListLt, List.getElem_map]
  have hmem : (filterLe ⟨k - 1, by omega⟩ (initSeg x N))[i]'hi' ∈
      (initSeg x N).filter (fun z ↦ decide (z ≤ ⟨k - 1, by omega⟩)) :=
    filterLe_def (⟨k - 1, by omega⟩ : Fin (k + 1)) (initSeg x N) ▸ List.getElem_mem hi'
  exact castSucc_castPred hk (of_decide_eq_true (List.mem_filter.mp hmem).2)

private noncomputable def infFilterLtLast {k : ℕ} (hk : 0 < k) (x : ℕ → Fin (k + 1)) : ℕ → Fin k :=
  let _ : Inhabited (Fin k) := ⟨⟨0, hk⟩⟩
  infStreamOfPrefix (filterListLt hk x)

private lemma map_castSucc_initSeg_infFilterLtLast {k : ℕ} (hk : 0 < k) (x : ℕ → Fin (k + 1))
    (N : ℕ) :
    (initSeg (infFilterLtLast hk x) (filterLe ⟨k - 1, by omega⟩ (initSeg x N)).length).map
        Fin.castSucc =
      filterLe ⟨k - 1, by omega⟩ (initSeg x N) := by
  let _ : Inhabited (Fin k) := ⟨⟨0, hk⟩⟩
  have hlen : (filterListLt hk x N).length = (filterLe ⟨k - 1, by omega⟩ (initSeg x N)).length := by
    simp [filterListLt]
  rw [← hlen]
  change (initSeg (infStreamOfPrefix (filterListLt hk x)) (filterListLt hk x N).length).map
    Fin.castSucc = _
  rw [initSeg_infStreamOfPrefix (fun m n hmn ↦ prefix_of_step (filterListLt_step hk x) hmn),
    map_castSucc_filterListLt]

private lemma castSucc_infFilterLtLast_of_le {k : ℕ} (hk : 0 < k) (x : ℕ → Fin (k + 1))
    {i m : ℕ} (hlm : (filterLe ⟨k - 1, by omega⟩ (initSeg x i)).length = m)
    (hxle : x i ≤ ⟨k - 1, by omega⟩) :
    Fin.castSucc (infFilterLtLast hk x m) = x i := by
  have hstep : filterLe ⟨k - 1, by omega⟩ (initSeg x (i + 1)) =
      filterLe ⟨k - 1, by omega⟩ (initSeg x i) ++ [x i] := by
    simp [initSeg_succ, filterLe_append_singleton, hxle]
  have hm_lt : m < (filterLe ⟨k - 1, by omega⟩ (initSeg x (i + 1))).length := by
    rw [hstep, List.length_append, List.length_singleton]; omega
  have h1 : ((initSeg (infFilterLtLast hk x)
        (filterLe ⟨k - 1, by omega⟩ (initSeg x (i + 1))).length).map Fin.castSucc)[m]'
      (by rw [List.length_map, length_initSeg]; exact hm_lt) =
      Fin.castSucc (infFilterLtLast hk x m) := by
    rw [List.getElem_map, getElem_initSeg]
  have h2 := getElem_eq_of_list_eq (map_castSucc_initSeg_infFilterLtLast hk x (i + 1))
    (by rw [List.length_map, length_initSeg]; exact hm_lt) hm_lt
  have h3 := getElem_eq_of_list_eq hstep hm_lt
    (by rw [List.length_append, List.length_singleton]; omega)
  rw [List.getElem_append_right hlm.le] at h3
  simp only [hlm, Nat.sub_self, List.getElem_cons_zero] at h3
  exact h1.symm.trans (h2.trans h3)

private lemma filterListLt_unbounded {k : ℕ} (hk : 0 < k) {x : ℕ → Fin (k + 1)}
    (hx : x ∈ flushingSet (k + 1)) (M : ℕ) :
    ∃ N, M ≤ (filterListLt hk x N).length := by
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    rcases ih with ⟨N₀, hN₀⟩
    rcases (mem_flushingSet_iff.mp hx).2 ⟨0, Nat.zero_lt_succ k⟩ N₀ with ⟨N₁, h01, hx1⟩
    refine ⟨N₁ + 1, ?_⟩
    have hstep : filterListLt hk x (N₁ + 1) = filterListLt hk x N₁ ++ [⟨0, hk⟩] := by
      simp [filterListLt, initSeg_succ, filterLe_append_singleton, hx1, castPred, hk]
    have hlen01 := (prefix_of_step (filterListLt_step hk x) h01).length_le
    rw [hstep, List.length_append, List.length_singleton]
    omega

private lemma infFilterLtLast_mem_flushingSet {k : ℕ} (hk : 0 < k) {x : ℕ → Fin (k + 1)}
    (hx : x ∈ flushingSet (k + 1)) : infFilterLtLast hk x ∈ flushingSet k := by
  rw [mem_flushingSet_iff]
  refine ⟨fun r hr ℓ hrℓ q ↦ ?_, fun a q ↦ ?_⟩
  · rcases filterListLt_unbounded hk hx q with ⟨Q, hQ⟩
    rcases (mem_flushingSet_iff.mp hx).1 r (by omega) (Fin.castSucc ℓ)
      (by simpa using hrℓ) Q with ⟨N, hQN, hrc⟩
    have hlen_le := (prefix_of_step (filterListLt_step hk x) hQN).length_le
    refine ⟨(filterLe ⟨k - 1, by omega⟩ (initSeg x N)).length, ?_, ?_⟩
    · simp only [filterListLt, List.length_map] at hQ hlen_le; omega
    · rw [← rowCount_map_of_strictMono Fin.strictMono_castSucc r ℓ,
        map_castSucc_initSeg_infFilterLtLast,
        rowCount_filterLe (Fin.le_def.mpr (show ℓ.val ≤ k - 1 by omega))]
      exact hrc
  · rcases filterListLt_unbounded hk hx q with ⟨Q, hQ⟩
    rcases (mem_flushingSet_iff.mp hx).2 (Fin.castSucc a) Q with ⟨N, hQN, hxN⟩
    have hlen_le := (prefix_of_step (filterListLt_step hk x) hQN).length_le
    set m := (filterLe ⟨k - 1, by omega⟩ (initSeg x N)).length
    have hq_le : q ≤ m := by simp only [filterListLt, List.length_map] at hQ hlen_le; omega
    have hxle : x N ≤ (⟨k - 1, by omega⟩ : Fin (k + 1)) := by
      rw [hxN]; exact Fin.le_def.mpr (show a.val ≤ k - 1 by omega)
    refine ⟨m, hq_le, Fin.castSucc_injective k ?_⟩
    rw [castSucc_infFilterLtLast_of_le hk x rfl hxle, hxN]

/-! ### Lemma `l:tails`, Theorem `th:part`, and partition refinements -/

private lemma rowBump_count_add_bumped' {α : Type*} [LinearOrder α] (a ℓ : α) (row : List α) :
    (TauCeti.rowBump a row).1.count ℓ + (TauCeti.rowBump a row).2.toList.count ℓ =
      (if a = ℓ then 1 else 0) + row.count ℓ := by
  have hc := (TauCeti.rowBump_perm a row).count_eq ℓ
  rw [List.count_append, List.count_cons] at hc
  split_ifs with h
  · subst h; simp only [beq_self_eq_true, ↓reduceIte] at hc; omega
  · have hbeq : (a == ℓ) = false := beq_false_of_ne h
    rw [hbeq] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hc
    omega

/-- **Lemma 3 on `flushingSet k`** (Section 4.2): For `x, y ∈ flushingSet k`,
`youngTailRel n x y` holds if and only if `P([x]_n) = P([y]_n)` and `{x}_{n+1} = {y}_{n+1}`. -/
theorem lemma_tails_on_flushingSet {k : ℕ} {x y : ℕ → Fin k}
    (hx : x ∈ flushingSet k) (hy : y ∈ flushingSet k) (n : ℕ) :
    youngTailRel n x y ↔ rskP (initSeg x n) = rskP (initSeg y n) ∧ wordTail x n = wordTail y n := by
  constructor
  · revert x y n
    induction k with
    | zero => intro x _ _ _ _; exact Fin.elim0 (x 0)
    | succ k ih =>
      intro x y hx hy n htail
      by_cases hk0 : k = 0
      · subst hk0
        have hxy : x = y := funext fun i ↦ Fin.ext (by omega)
        subst hxy; exact ⟨rfl, rfl⟩
      have hk : 0 < k := Nat.pos_of_ne_zero hk0
      set L : Fin (k + 1) := Fin.last k
      set ℓ : Fin (k + 1) := ⟨k - 1, by omega⟩
      have hle_iff_ne : ∀ z : Fin (k + 1), z ≤ ℓ ↔ z ≠ L := fun z ↦ by
        simp only [ℓ, L, Fin.le_def, Fin.ne_iff_vne, Fin.val_last]; omega
      -- Step 1: Apply IH to `infBumpSeq`
      set bx := infBumpSeq hk x
      set by_ := infBumpSeq hk y
      have hblen_eq : ∀ i ≥ n,
          (bumpOnce (initSeg x i)).length = (bumpOnce (initSeg y i)).length := fun i hi ↦ by
        have h1 := length_bumpOnce_add_rowLen_zero (initSeg x i)
        have h2 := length_bumpOnce_add_rowLen_zero (initSeg y i)
        rw [length_initSeg] at h1 h2
        rw [(youngTailRel_iff n x y).mp htail i hi] at h1
        omega
      set n'' := (bumpOnce (initSeg x n)).length
      have hbtail : youngTailRel n'' bx by_ := by
        rw [youngTailRel_iff]
        intro M hM
        rcases exists_length_bumpOnce_eq hk hx hM with ⟨N, hnN, hMx⟩
        have hMy : (bumpOnce (initSeg y N)).length = M := (hblen_eq N hnN).symm.trans hMx
        conv_lhs => rw [← hMx]
        conv_rhs => rw [← hMy]
        rw [← rskShape_map_of_strictMono Fin.strictMono_succ (initSeg bx _),
          ← rskShape_map_of_strictMono Fin.strictMono_succ (initSeg by_ _),
          map_succ_initSeg_infBumpSeq, map_succ_initSeg_infBumpSeq]
        apply YoungDiagram.rowLen_injective
        funext r
        rw [rowLen_rskShape, rowLen_rskShape, rskP_bumpOnce, rskP_bumpOnce]
        have hget : ∀ (w : List (Fin (k + 1))),
            ((rskP w).tail.getD r []).length = (rskShape w).rowLen (r + 1) := fun w ↦ by
          rw [rowLen_rskShape]; cases rskP w <;> simp
        rw [hget, hget, (youngTailRel_iff n x y).mp htail N hnN]
      rcases ih (infBumpSeq_mem_flushingSet hk hx) (infBumpSeq_mem_flushingSet hk hy) n'' hbtail
        with ⟨hPb, hwtb⟩
      have htailP_n : (rskP (initSeg x n)).tail = (rskP (initSeg y n)).tail := by
        have h1 := congrArg (List.map (List.map Fin.succ)) hPb
        rw [← rskP_map_of_strictMono Fin.strictMono_succ (initSeg bx _),
          ← rskP_map_of_strictMono Fin.strictMono_succ (initSeg by_ _)] at h1
        conv_lhs at h1 => rw [show n'' = (bumpOnce (initSeg x n)).length from rfl]
        conv_rhs at h1 => rw [show n'' = (bumpOnce (initSeg y n)).length from hblen_eq n le_rfl]
        rw [map_succ_initSeg_infBumpSeq, map_succ_initSeg_infBumpSeq, rskP_bumpOnce,
          rskP_bumpOnce] at h1
        exact h1
      have hbump_eq : ∀ i ≥ n,
          (TauCeti.rowBump (x i) ((rskP (initSeg x i)).headD [])).2 =
            (TauCeti.rowBump (y i) ((rskP (initSeg y i)).headD [])).2 := fun i hi ↦ by
        have hlen_i := hblen_eq i hi
        have hlen_i1 := hblen_eq (i + 1) (Nat.le_succ_of_le hi)
        rw [initSeg_succ, initSeg_succ, bumpOnce_append_singleton, bumpOnce_append_singleton,
          List.length_append, List.length_append] at hlen_i1
        cases hoptx : (TauCeti.rowBump (x i) ((rskP (initSeg x i)).headD [])).2 with
        | none =>
          cases hopty : (TauCeti.rowBump (y i) ((rskP (initSeg y i)).headD [])).2 with
          | none => rfl
          | some byv =>
            rw [hoptx, hopty] at hlen_i1
            simp at hlen_i1
            omega
        | some bxv =>
          cases hopty : (TauCeti.rowBump (y i) ((rskP (initSeg y i)).headD [])).2 with
          | none =>
            rw [hoptx, hopty] at hlen_i1
            simp at hlen_i1
            omega
          | some byv =>
            congr 1
            set m := (bumpOnce (initSeg x i)).length
            have hm_ge : n'' ≤ m :=
              (prefix_of_step (L := fun t ↦ bumpOnce (initSeg x t))
                (bumpOnce_initSeg_step x) hi).length_le
            have hbx_by : bx m = by_ m := wordTail_eq_iff.mp hwtb m hm_ge
            rw [← succ_infBumpSeq_of_bump hk x rfl hoptx,
              ← succ_infBumpSeq_of_bump hk y hlen_i.symm hopty]
            exact congrArg Fin.succ hbx_by
      -- Step 2: Prove `firstRowCount L` agrees for all `i ≥ n` and `x i = L ↔ y i = L`
      have hfrc_le : ∀ {u v : ℕ → Fin (k + 1)}, u ∈ flushingSet (k + 1) →
          (∀ i ≥ n, (TauCeti.rowBump (u i) ((rskP (initSeg u i)).headD [])).2 =
            (TauCeti.rowBump (v i) ((rskP (initSeg v i)).headD [])).2) →
          ∀ i ≥ n, firstRowCount L (initSeg u i) ≤ firstRowCount L (initSeg v i) := by
        intro u v hu hbeq m hm
        by_contra hgt
        push Not at hgt
        have hstay : ∀ j ≥ m, firstRowCount L (initSeg v j) < firstRowCount L (initSeg u j) := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => exact hgt
          | succ j hj ihj =>
            have hjn : n ≤ j := le_trans hm hj
            have hcu := rowBump_count_add_bumped' (u j) L ((rskP (initSeg u j)).getD 0 [])
            have hcv := rowBump_count_add_bumped' (v j) L ((rskP (initSeg v j)).getD 0 [])
            rw [← getD_zero_rskP_append_singleton, ← initSeg_succ, ← firstRowCount_def,
              ← firstRowCount_def] at hcu hcv
            have hbe := hbeq j hjn
            rw [← getD_zero_eq_headD, ← getD_zero_eq_headD] at hbe
            cases hopt : (TauCeti.rowBump (u j) ((rskP (initSeg u j)).getD 0 [])).2 with
            | none =>
              have hoptv : (TauCeti.rowBump (v j) ((rskP (initSeg v j)).getD 0 [])).2 = none :=
                hbe.symm.trans hopt
              have hLmem : L ∈ (rskP (initSeg u j)).getD 0 [] :=
                List.count_pos_iff.mp (by rw [← firstRowCount_def]; omega)
              have hLu : L ≤ u j := (TauCeti.rowBump_snd_eq_none_iff _ _).mp hopt L hLmem
              have huj : u j = L := le_antisymm (Fin.le_last _) hLu
              rw [hopt, Option.toList_none, List.count_nil, add_zero, huj] at hcu
              rw [hoptv, Option.toList_none, List.count_nil, add_zero] at hcv
              simp only [↓reduceIte] at hcu
              split_ifs at hcv <;> omega
            | some b =>
              have hoptv : (TauCeti.rowBump (v j) ((rskP (initSeg v j)).getD 0 [])).2 = some b :=
                hbe.symm.trans hopt
              have hu_ne : u j ≠ L := ne_of_lt (lt_of_lt_of_le
                (TauCeti.lt_of_rowBump_snd_eq_some hopt) (Fin.le_last b))
              have hv_ne : v j ≠ L := ne_of_lt (lt_of_lt_of_le
                (TauCeti.lt_of_rowBump_snd_eq_some hoptv) (Fin.le_last b))
              rw [hopt] at hcu; rw [hoptv] at hcv
              simp only [hu_ne, hv_ne, ↓reduceIte, zero_add] at hcu hcv
              omega
        rcases (mem_flushingSet_iff.mp hu).1 0 (Nat.zero_lt_succ k) L
          (by simpa [L] using hk) m with ⟨j, hmj, hj0⟩
        have hst := hstay j hmj
        have hzero : firstRowCount L (initSeg u j) = 0 := by
          rw [firstRowCount_def, ← rowCount_def]; exact hj0
        omega
      have hfrc_eq : ∀ i ≥ n,
          firstRowCount L (initSeg x i) = firstRowCount L (initSeg y i) := fun i hi ↦
        le_antisymm (hfrc_le hx hbump_eq i hi)
          (hfrc_le hy (fun j hj ↦ (hbump_eq j hj).symm) i hi)
      have hL_iff : ∀ i ≥ n, x i = L ↔ y i = L := fun i hi ↦ by
        have hcx := rowBump_count_add_bumped' (x i) L ((rskP (initSeg x i)).getD 0 [])
        have hcy := rowBump_count_add_bumped' (y i) L ((rskP (initSeg y i)).getD 0 [])
        rw [← getD_zero_rskP_append_singleton, ← initSeg_succ, ← firstRowCount_def,
          ← firstRowCount_def] at hcx hcy
        have hbe := hbump_eq i hi
        rw [← getD_zero_eq_headD, ← getD_zero_eq_headD] at hbe
        rw [hbe, hfrc_eq i hi, hfrc_eq (i + 1) (Nat.le_succ_of_le hi)] at hcx
        by_cases hxi : x i = L <;> by_cases hyi : y i = L <;> simp [hxi, hyi] at hcx hcy ⊢ <;> omega
      -- Step 3: Pass to `infFilterLtLast`
      have htailP_all : ∀ i ≥ n, (rskP (initSeg x i)).tail = (rskP (initSeg y i)).tail := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => exact htailP_n
        | succ i hi ihi =>
          rw [← rskP_bumpOnce, ← rskP_bumpOnce, initSeg_succ, initSeg_succ,
            bumpOnce_append_singleton, bumpOnce_append_singleton, hbump_eq i hi]
          cases (TauCeti.rowBump (y i) ((rskP (initSeg y i)).headD [])).2 with
          | none =>
            simp only [Option.toList_none, List.append_nil, rskP_bumpOnce]; exact ihi
          | some b =>
            simp only [Option.toList_some, rskP_append_singleton, rskP_bumpOnce, ihi]
      have hflen_eq : ∀ i ≥ n, (filterLe ℓ (initSeg x i)).length =
          (filterLe ℓ (initSeg y i)).length := fun i hi ↦ by
        have hpart : ∀ z : ℕ → Fin (k + 1),
            (filterLe ℓ (initSeg z i)).length + (initSeg z i).count L = i := fun z ↦ by
          have h1 := List.length_eq_length_filter_add (l := initSeg z i)
            (f := fun a ↦ decide (a ≤ ℓ))
          have h2 : ((initSeg z i).filter (fun a ↦ !decide (a ≤ ℓ))).length =
              (initSeg z i).count L := by
            rw [List.count_eq_length_filter]
            congr 1; apply List.filter_congr
            intro a _; by_cases h : a = L
            · subst h; simp [show ℓ < L from Fin.lt_def.mpr (by simp [ℓ, L]; omega)]
            · simp [h, (hle_iff_ne a).mpr h]
          rw [length_initSeg, ← filterLe_def] at h1; omega
        have hcnt : ∀ z : ℕ → Fin (k + 1), (initSeg z i).count L =
            firstRowCount L (initSeg z i) + ((rskP (initSeg z i)).tail).flatten.count L := by
          intro z
          rw [← (flatten_rskP_perm (initSeg z i)).count_eq L, firstRowCount_def]
          cases rskP (initSeg z i) <;> simp [List.flatten_cons, List.count_append]
        have hx1 := hpart x; have hy1 := hpart y
        rw [hcnt x] at hx1; rw [hcnt y] at hy1
        rw [hfrc_eq i hi, htailP_all i hi] at hx1
        omega
      set fx := infFilterLtLast hk x
      set fy := infFilterLtLast hk y
      set n' := (filterLe ℓ (initSeg x n)).length
      have hftail : youngTailRel n' fx fy := by
        rw [youngTailRel_iff]
        intro M hM
        have hM' : (filterListLt hk x n).length ≤ M := by simpa [filterListLt, n'] using hM
        rcases exists_length_eq_of_step_unbounded (filterListLt_step hk x)
          (filterListLt_unbounded hk hx) hM' with ⟨N, hnN, hMN⟩
        have hMx : (filterLe ℓ (initSeg x N)).length = M := by simpa [filterListLt] using hMN
        have hMy : (filterLe ℓ (initSeg y N)).length = M := (hflen_eq N hnN).symm.trans hMx
        conv_lhs => rw [← hMx]
        conv_rhs => rw [← hMy]
        rw [← rskShape_map_of_strictMono Fin.strictMono_castSucc (initSeg fx _),
          ← rskShape_map_of_strictMono Fin.strictMono_castSucc (initSeg fy _),
          map_castSucc_initSeg_infFilterLtLast, map_castSucc_initSeg_infFilterLtLast]
        apply YoungDiagram.rowLen_injective
        funext r
        rw [rowLen_rskShape, rowLen_rskShape, ← getD_rskP_filterLe, ← getD_rskP_filterLe]
        cases r with
        | zero =>
          have hrow0 : ∀ z : ℕ → Fin (k + 1),
              (((rskP (initSeg z N)).getD 0 []).filter (fun a ↦ decide (a ≤ ℓ))).length +
                firstRowCount L (initSeg z N) = (rskShape (initSeg z N)).rowLen 0 := fun z ↦ by
            rw [rowLen_rskShape, firstRowCount_def, List.count_eq_length_filter]
            have h1 := List.length_eq_length_filter_add (l := (rskP (initSeg z N)).getD 0 [])
              (f := fun a ↦ decide (a ≤ ℓ))
            have h2 : (((rskP (initSeg z N)).getD 0 []).filter (fun a ↦ !decide (a ≤ ℓ))).length =
                (((rskP (initSeg z N)).getD 0 []).filter (fun a ↦ a == L)).length := by
              congr 1; apply List.filter_congr
              intro a _; by_cases h : a = L
              · subst h; simp [show ℓ < L from Fin.lt_def.mpr (by simp [ℓ, L]; omega)]
              · simp [h, (hle_iff_ne a).mpr h]
            omega
          have hx0 := hrow0 x; have hy0 := hrow0 y
          rw [hfrc_eq N hnN, (youngTailRel_iff n x y).mp htail N hnN] at hx0
          dsimp only [ℓ] at hx0 hy0
          omega
        | succ r =>
          have hget : ∀ z : ℕ → Fin (k + 1),
              (rskP (initSeg z N)).getD (r + 1) [] = (rskP (initSeg z N)).tail.getD r [] := by
            intro z; cases rskP (initSeg z N) <;> simp
          rw [hget x, hget y, htailP_all N hnN]
      rcases ih (infFilterLtLast_mem_flushingSet hk hx) (infFilterLtLast_mem_flushingSet hk hy)
        n' hftail with ⟨hPf, hwtf⟩
      have hPf_cast : rskP (filterLe ℓ (initSeg x n)) = rskP (filterLe ℓ (initSeg y n)) := by
        have h1 := congrArg (List.map (List.map Fin.castSucc)) hPf
        rw [← rskP_map_of_strictMono Fin.strictMono_castSucc (initSeg fx _),
          ← rskP_map_of_strictMono Fin.strictMono_castSucc (initSeg fy _)] at h1
        conv_lhs at h1 => rw [show n' = (filterLe ℓ (initSeg x n)).length from rfl]
        conv_rhs at h1 =>
          rw [show n' = (filterLe ℓ (initSeg y n)).length from hflen_eq n le_rfl]
        rw [map_castSucc_initSeg_infFilterLtLast, map_castSucc_initSeg_infFilterLtLast] at h1
        exact h1
      have hrow0_eq : (rskP (initSeg x n)).getD 0 [] = (rskP (initSeg y n)).getD 0 [] := by
        apply list_eq_of_perm_sortedLE (getD_zero_rskP_sortedLE _) (getD_zero_rskP_sortedLE _)
        rw [List.perm_iff_count]
        intro a
        by_cases haL : a = L
        · subst haL; simpa [firstRowCount_def] using hfrc_eq n le_rfl
        · have hale : a ≤ ℓ := (hle_iff_ne a).mpr haL
          have h1 := rowCount_filterLe hale 0 (initSeg x n)
          have h2 := rowCount_filterLe hale 0 (initSeg y n)
          rw [rowCount_def, rowCount_def] at h1 h2
          rw [← h1, ← h2, hPf_cast]
      refine ⟨rskP_eq_of_getD_zero_and_tail hrow0_eq htailP_n, ?_⟩
      rw [wordTail_eq_iff]
      intro i hi
      by_cases hxi : x i = L
      · exact hxi.trans ((hL_iff i hi).mp hxi).symm
      · have hyi : y i ≠ L := fun h ↦ hxi ((hL_iff i hi).mpr h)
        have hxle : x i ≤ ℓ := (hle_iff_ne _).mpr hxi
        have hyle : y i ≤ ℓ := (hle_iff_ne _).mpr hyi
        set m := (filterLe ℓ (initSeg x i)).length
        have hm_ge : n' ≤ m := by
          have h := (prefix_of_step (filterListLt_step hk x) hi).length_le
          simpa [filterListLt, n', m] using h
        have hfx_fy : fx m = fy m := wordTail_eq_iff.mp hwtf m hm_ge
        rw [← castSucc_infFilterLtLast_of_le hk x rfl hxle,
          ← castSucc_infFilterLtLast_of_le hk y (hflen_eq i hi).symm hyle]
        exact congrArg Fin.castSucc hfx_fy
  · rintro ⟨hP, hwt⟩
    exact youngTailRel_of_rskP_eq_and_wordTail_eq hP hwt

/-- **Theorem 1** (Section 3): Description of the Young cylinder partition `\bar{ξ}_n`
(coplactic classes) and the Young tail partition `\bar{η}_n` (plactic classes paired with tails,
mod 0 under `bernoulliMeasure p`). -/
theorem theorem_part {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) (n : ℕ) :
    (∀ x : ℕ → Fin k,
      {y | youngCylRel n x y} =
        {y | initSeg y n ∈ coplacticClass (rskQTableau (initSeg x n)) n}) ∧
    ∃ Ω₀ : Set (ℕ → Fin k), MeasurableSet Ω₀ ∧ bernoulliMeasure p Ω₀ᶜ = 0 ∧
      ∀ x ∈ Ω₀, ∀ y ∈ Ω₀,
        youngTailRel n x y ↔
          initSeg y n ∈ placticClass (rskP (initSeg x n)) n ∧
            wordTail y n = wordTail x n := by
  refine ⟨fun x ↦ youngCylRel_class_eq_coplacticClass n x,
    flushingSet k, measurableSet_flushingSet k, bernoulliMeasure_flushingSet_compl hp,
    fun x hx y hy ↦ ?_⟩
  rw [lemma_tails_on_flushingSet hx hy n, mem_placticClass_iff, length_initSeg]
  exact ⟨fun ⟨hP, ht⟩ ↦ ⟨⟨rfl, hP.symm⟩, ht.symm⟩, fun ⟨⟨_, hP⟩, ht⟩ ↦ ⟨hP.symm, ht.symm⟩⟩

/-- **Corollary** (Section 4.2, lines 269–273): General partition refinements
`\bar{ξ}_n ≺ σ_n`, `ζ_n ≺ \bar{η}_n` (mod 0), and `τ_n ≺ ζ_n`. -/
theorem general_partition_refinements {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) (n : ℕ) :
    Refines (youngCylRel (α := Fin k) n) (bernoulliCylRel n) ∧
      RefinesModZero (bernoulliMeasure p) (deFinettiRel n) (youngTailRel n) ∧
      Refines (bernoulliTailRel (α := Fin k) n) (deFinettiRel n) := by
  refine ⟨youngCylRel_refines_bernoulliCylRel n, ?_, bernoulliTailRel_refines_deFinettiRel n⟩
  rw [refinesModZero_iff]
  refine ⟨flushingSet k, measurableSet_flushingSet k, bernoulliMeasure_flushingSet_compl hp,
    fun x hx y hy hxy ↦ ?_⟩
  rcases (lemma_tails_on_flushingSet hx hy n).mp hxy with ⟨hP, hwt⟩
  rw [deFinettiRel_iff]
  refine ⟨hwt, ?_⟩
  have h1 := flatten_rskP_perm (initSeg x n)
  have h2 := flatten_rskP_perm (initSeg y n)
  rw [hP] at h1
  exact h1.symm.trans h2

end Papers.arxiv_2101_06080
