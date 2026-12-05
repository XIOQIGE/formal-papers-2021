module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Slobodin, Gary MacGillivray, Wendy
   Myrvold, "Proving exact values for the $2$-limited broadcast domination number on grid
   graphs", arXiv:2110.08943, https://arxiv.org/abs/2110.08943, DOI:
   https://doi.org/10.46298/dmtcs.11478. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08943.ColumnMoves

/-!
# Certified Transfer-Automaton and Slack-Congruence Lower Bounds

Four-step sliding-window state transitions, row-automorphism symmetry canonicalization, binary
decision-trie lookup, and potential / modular slack-congruence lower-bound theorems for
$2$-limited broadcast domination on narrow grid cylinders and tori $G \mathbin{\square} C_n$
($1 \le m \le 6$, $1 \le n$), proved under standard Lean axioms inside
`namespace Papers.arxiv_2110_08943`.

Scanning a Pareto-dominating column-move sequence around $C_n$ via a four-step sliding window
(`rawStateAt`) produces a finite-memory state trajectory whose symmetries under a subgroup of row
automorphisms `perms : List Perm6` are quotiented by lexicographic canonicalization (`canonState`).
Annotated potential certificates stored in a collision-free binary decision trie (`StateTrie`)
yield both pure amortized average-cost lower bounds
$B n \le A \gamma_{b,2}(G \mathbin{\square} C_n)$ (`automaton_cost_mul_ge`) and modular slack
congruences (`exists_automaton_slack_congr`).

## Main declarations

- **Transfer automaton and symmetry quotienting**: `Papers.arxiv_2110_08943.RawState.le`,
  `Papers.arxiv_2110_08943.RawState.lt`, `Papers.arxiv_2110_08943.RawState.perm`,
  `Papers.arxiv_2110_08943.RawState.getBit`, `Papers.arxiv_2110_08943.rawRoot`,
  `Papers.arxiv_2110_08943.rawStep`, `Papers.arxiv_2110_08943.rawStateAt`,
  `Papers.arxiv_2110_08943.rawStep_rawStateAt`,
  `Papers.arxiv_2110_08943.rawStateAt_u2_andNot_isZero`,
  `Papers.arxiv_2110_08943.minRawState`, `Papers.arxiv_2110_08943.canonState`,
  `Papers.arxiv_2110_08943.checkGroupAndMoves`, `Papers.arxiv_2110_08943.canonState_perm_eq`,
  `Papers.arxiv_2110_08943.exists_canon_step_of_checkGroupAndMoves`.
- **Decision-trie certificates and lower-bound theorems**:
  `Papers.arxiv_2110_08943.StateTrie.lookup`, `Papers.arxiv_2110_08943.StateTrie.all`,
  `Papers.arxiv_2110_08943.StateTrie.all_branch_of_eq_true`,
  `Papers.arxiv_2110_08943.StateTrie.lookup_of_all`,
  `Papers.arxiv_2110_08943.checkAutoRoot`, `Papers.arxiv_2110_08943.checkAutoTransPure`,
  `Papers.arxiv_2110_08943.checkAutoTrans`, `Papers.arxiv_2110_08943.automaton_cost_mul_ge`,
  `Papers.arxiv_2110_08943.exists_automaton_slack_congr`.

## Source correspondence

Corresponds to `computational_paper.tex` (`arXiv:2110.08943`):
- `` and ``: four-column sliding-window boundary tracking and
  row-symmetry quotienting (`rawStateAt`, `canonState`, `checkGroupAndMoves`).
- ``, ``, ``,
  ``, ``, ``:
  certified potential and modular slack lower-bound engines (`automaton_cost_mul_ge`,
  `exists_automaton_slack_congr`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

/-! ### 1. Four-Tuple Automaton State, Four-Step Warm-Up, and Group Quotienting -/

/-- Lexicographic linear order `≤` on `RawState`. -/
@[expose] def RawState.le (s t : RawState) : Bool :=
  lexCombine Mask6.le s.p1 t.p1 (lexCombine Mask6.le s.p2 t.p2
    (lexCombine Mask6.le s.u2 t.u2 (lexCombine Mask6.le s.u1 t.u1 true)))
/-- Strict lexicographic order `<` on `RawState`. -/
@[expose] def RawState.lt (s t : RawState) : Bool := s.le t && !(t.le s)

@[simp] theorem RawState.le_refl (s : RawState) : s.le s = true := by
  simp [RawState.le]
/-- Antisymmetry of `RawState.le`. -/
theorem RawState.le_antisymm {s t : RawState} (h1 : s.le t = true) (h2 : t.le s = true) :
    s = t := by
  obtain ⟨e1, h1, h2⟩ := lexCombine_antisymm (fun _ _ ↦ Mask6.le_antisymm) h1 h2
  obtain ⟨e2, h1, h2⟩ := lexCombine_antisymm (fun _ _ ↦ Mask6.le_antisymm) h1 h2
  obtain ⟨e3, h1, h2⟩ := lexCombine_antisymm (fun _ _ ↦ Mask6.le_antisymm) h1 h2
  obtain ⟨e4, _, _⟩ := lexCombine_antisymm (fun _ _ ↦ Mask6.le_antisymm) h1 h2
  exact RawState.ext e1 e2 e3 e4
/-- Transitivity of `RawState.le`. -/
theorem RawState.le_trans {s t u : RawState} (h1 : s.le t = true) (h2 : t.le u = true) :
    s.le u = true :=
  lexCombine_trans (fun _ _ ↦ Mask6.le_antisymm) (fun _ _ _ ↦ Mask6.le_trans)
    (lexCombine_trans (fun _ _ ↦ Mask6.le_antisymm) (fun _ _ _ ↦ Mask6.le_trans)
      (lexCombine_trans (fun _ _ ↦ Mask6.le_antisymm) (fun _ _ _ ↦ Mask6.le_trans)
        (lexCombine_trans (fun _ _ ↦ Mask6.le_antisymm) (fun _ _ _ ↦ Mask6.le_trans)
          (fun _ _ ↦ rfl)))) h1 h2
/-- Totality of `RawState.le`. -/
theorem RawState.le_total (s t : RawState) : s.le t = true ∨ t.le s = true :=
  lexCombine_total Mask6.le_total <| lexCombine_total Mask6.le_total <|
    lexCombine_total Mask6.le_total <| lexCombine_total Mask6.le_total (Or.inl rfl)

/-- Permute all four component masks of `s : RawState` by `g : Perm6`. -/
@[expose] def RawState.perm (s : RawState) (g : Perm6) : RawState :=
  ⟨s.p1.perm g, s.p2.perm g, s.u2.perm g, s.u1.perm g⟩
@[simp] theorem RawState.perm_p1 (s : RawState) (g : Perm6) : (s.perm g).p1 = s.p1.perm g := rfl
@[simp] theorem RawState.perm_p2 (s : RawState) (g : Perm6) : (s.perm g).p2 = s.p2.perm g := rfl
@[simp] theorem RawState.perm_u2 (s : RawState) (g : Perm6) : (s.perm g).u2 = s.u2.perm g := rfl
@[simp] theorem RawState.perm_u1 (s : RawState) (g : Perm6) : (s.perm g).u1 = s.u1.perm g := rfl
@[simp] theorem RawState.perm_id (s : RawState) : s.perm Perm6.id = s := by
  cases s; simp [RawState.perm]
/-- Composition law `(s.perm g).perm h = s.perm (g.comp h)` when `h.checkValid m = true`. -/
theorem RawState.perm_comp {m : Nat} (hm : m ≤ 6) (s : RawState) (g : Perm6) {h : Perm6}
    (hh : h.checkValid m = true) : (s.perm g).perm h = s.perm (g.comp h) := by
  cases s; simp [RawState.perm, Mask6.perm_comp hm _ g hh]

/-- Extract bit `0 ≤ bit < 24` of `s : RawState` (`0..5` from `p1`, `6..11` from `p2`,
`12..17` from `u2`, `18..23` from `u1`, and `false` for `24 ≤ bit`). -/
@[expose] def RawState.getBit (s : RawState) : Nat → Bool
  | 0 => s.p1.b0 | 1 => s.p1.b1 | 2 => s.p1.b2 | 3 => s.p1.b3 | 4 => s.p1.b4 | 5 => s.p1.b5
  | 6 => s.p2.b0 | 7 => s.p2.b1 | 8 => s.p2.b2 | 9 => s.p2.b3 | 10 => s.p2.b4 | 11 => s.p2.b5
  | 12 => s.u2.b0 | 13 => s.u2.b1 | 14 => s.u2.b2 | 15 => s.u2.b3 | 16 => s.u2.b4 | 17 => s.u2.b5
  | 18 => s.u1.b0 | 19 => s.u1.b1 | 20 => s.u1.b2 | 21 => s.u1.b3 | 22 => s.u1.b4 | 23 => s.u1.b5
  | _ => false

/-- Warm-up root state `⟨Mask6.full m, Mask6.full m, Mask6.zero, Mask6.zero⟩`. -/
@[expose] def rawRoot (m : Nat) : RawState := ⟨Mask6.full m, Mask6.full m, Mask6.zero, Mask6.zero⟩
/-- Deterministic automaton transition upon scanning a column move `mv : ColMove`. -/
@[expose] def rawStep (m : Nat) (s : RawState) (mv : ColMove) : RawState :=
  ⟨s.p2.or mv.c1, mv.c2, s.u1.andNot mv.c1, (Mask6.full m).andNot (s.p1.or mv.c0)⟩

/-- Equivariance of `rawStep` under any valid row permutation `g`. -/
theorem rawStep_perm {m : Nat} (hm : m ≤ 6) (s : RawState) (mv : ColMove) {g : Perm6}
    (hg : g.checkValid m = true) :
    (rawStep m s mv).perm g = rawStep m (s.perm g) (mv.perm g) := by
  simp [rawStep, RawState.perm, Mask6.or_perm, Mask6.andNot_perm, Mask6.full_perm hm hg]

/-- Four-step sliding-window automaton state at column `j : Fin n`, obtained by feeding
`mvSeq (j - 4), mvSeq (j - 3), mvSeq (j - 2), mvSeq (j - 1)` from `rawRoot m`. -/
@[expose] def rawStateAt (m : Nat) {n : Nat} [NeZero n] (mvSeq : Fin n → ColMove)
    (j : Fin n) : RawState :=
  rawStep m (rawStep m (rawStep m (rawStep m (rawRoot m)
    (mvSeq (j - 4))) (mvSeq (j - 3))) (mvSeq (j - 2))) (mvSeq (j - 1))

private lemma rawStep_four_shift (m : Nat) (m4 m3 m2 m1 m0 : ColMove) :
    rawStep m (rawStep m (rawStep m (rawStep m (rawStep m (rawRoot m) m4) m3) m2) m1) m0 =
      rawStep m (rawStep m (rawStep m (rawStep m (rawRoot m) m3) m2) m1) m0 := by
  simp only [rawRoot, rawStep, Mask6.andNot_or_self, Mask6.andNot_or_self_or, Mask6.zero_andNot]

private lemma fin_ofNat_add {n : ℕ} [NeZero n] (a b : ℕ) :
    Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by
  ext; simp [Fin.val_add]

/-- Exact finite-memory shift identity: stepping `rawStateAt m mvSeq j` by `mvSeq j` yields
`rawStateAt m mvSeq (j + 1)` identically for every `j : Fin n`. -/
theorem rawStep_rawStateAt (m : Nat) {n : Nat} [NeZero n] (mvSeq : Fin n → ColMove) (j : Fin n) :
    rawStep m (rawStateAt m mvSeq j) (mvSeq j) = rawStateAt m mvSeq (j + 1) := by
  dsimp only [rawStateAt]; rw [rawStep_four_shift]
  have h4 : (4 : Fin n) = (3 : Fin n) + 1 := fin_ofNat_add 3 1
  have h3 : (3 : Fin n) = (2 : Fin n) + 1 := fin_ofNat_add 2 1
  have h2 : (2 : Fin n) = (1 : Fin n) + 1 := fin_ofNat_add 1 1
  have e3 : j + 1 - 4 = j - 3 := by rw [h4]; abel
  have e2 : j + 1 - 3 = j - 2 := by rw [h3]; abel
  have e1 : j + 1 - 2 = j - 1 := by rw [h2]; abel
  have e0 : j + 1 - 1 = j := by abel
  rw [e3, e2, e1, e0]

/-- Because a `2`-limited dominating broadcast `f` dominates column `j - 2`, every uncovered row
in `(rawStateAt m mvSeq j).u2` is covered by `(mvSeq j).c2`. -/
theorem rawStateAt_u2_andNot_isZero {m n : ℕ} [NeZero n] {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] {adj : ℕ → ℕ → Bool} {f : Fin m × Fin n → ℕ} {mvSeq : Fin n → ColMove}
    (hm : m ≤ 6) (hadj : checkAdjMatch G adj = true)
    (hf : (G □ cycleGraph n).IsLimitedDominatingBroadcast 2 f)
    (hc0 : ∀ j : Fin n, (colMoveOf m adj (colFn f j)).c0.subset (mvSeq j).c0 = true)
    (hc1 : ∀ j : Fin n, (colMoveOf m adj (colFn f j)).c1.subset (mvSeq j).c1 = true)
    (hc2 : ∀ j : Fin n, (colMoveOf m adj (colFn f j)).c2.subset (mvSeq j).c2 = true)
    (j : Fin n) :
    ((rawStateAt m mvSeq j).u2.andNot (mvSeq j).c2).isZero = true := by
  rw [Mask6.isZero_eq_true_iff]; intro k
  simp only [rawStateAt, rawRoot, rawStep, Mask6.get_andNot, Mask6.get_or]
  by_cases hkm : k < m
  · obtain ⟨⟨r', c'⟩, hhears⟩ := isDominatingBroadcast_iff.mp hf.2 (⟨k, hkm⟩, j - 2)
    have hd_le : cycleDist n c' (j - 2) ≤ 2 := cycleDist_le_two_of_broadcastHears hf.1 hhears
    have hd_cases :
        cycleDist n c' (j - 2) = 0 ∨ cycleDist n c' (j - 2) = 1 ∨ cycleDist n c' (j - 2) = 2 := by
      omega
    rcases hd_cases with hd0 | hd1 | hd2
    · obtain ⟨_, hget⟩ := colMoveOf_c0_of_cycleDist_eq_zero hm hadj hf.1 hhears hd0
      simp [Mask6.subset_eq_true_iff.mp (hc0 (j - 2)) k hget]
    · obtain ⟨hc', hget⟩ := colMoveOf_c1_of_cycleDist_eq_one hm hadj hf.1 hhears hd1
      have hmv : (mvSeq c').c1.get k = true := Mask6.subset_eq_true_iff.mp (hc1 c') k hget
      rcases hc' with rfl | rfl
      · have heq : j - 2 - 1 = j - 3 := by
          rw [show (3 : Fin n) = (2 : Fin n) + 1 from fin_ofNat_add 2 1]; abel
        rw [heq] at hmv; simp [hmv]
      · have heq : j - 2 + 1 = j - 1 := by
          rw [show (2 : Fin n) = (1 : Fin n) + 1 from fin_ofNat_add 1 1]; abel
        rw [heq] at hmv; simp [hmv]
    · obtain ⟨hc', hget⟩ := colMoveOf_c2_of_cycleDist_eq_two hm hf.1 hhears hd2
      have hmv : (mvSeq c').c2.get k = true := Mask6.subset_eq_true_iff.mp (hc2 c') k hget
      rcases hc' with rfl | rfl
      · have heq : j - 2 - 2 = j - 4 := by
          rw [show (4 : Fin n) = (2 : Fin n) + 2 from fin_ofNat_add 2 2]; abel
        rw [heq] at hmv; simp [hmv]
      · have heq : j - 2 + 2 = j := by abel
        rw [heq] at hmv; simp [hmv]
  · simp [Bool.eq_false_iff.mpr fun ht ↦ hkm ((Mask6.get_full_eq_true_iff hm).mp ht)]

/-- Minimum of two `RawState`s under `RawState.le`. -/
@[expose] def minRawState (s t : RawState) : RawState := if s.le t then s else t
/-- Canonical representative of `s : RawState` under `perms : List Perm6`, defined as the
lexicographic minimum over `s :: perms.map s.perm`. -/
@[expose] def canonState (perms : List Perm6) (s : RawState) : RawState :=
  perms.foldl (fun acc g ↦ minRawState acc (s.perm g)) s

private lemma foldl_minRawState_mem :
    ∀ (xs : List RawState) (init : RawState), xs.foldl minRawState init ∈ init :: xs
  | [], _ => List.mem_cons_self
  | x :: xs, init => by
    simp only [List.foldl_cons]
    have ih := foldl_minRawState_mem xs (minRawState init x)
    by_cases hle : init.le x = true
    · have hm : minRawState init x = init := by simp [minRawState, hle]
      rw [hm] at ih ⊢
      rcases List.mem_cons.mp ih with h_eq | hmem
      · rw [h_eq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)
    · have hm : minRawState init x = x := by simp [minRawState, hle]
      rw [hm] at ih ⊢
      exact List.mem_cons_of_mem _ ih

private lemma foldl_minRawState_le :
    ∀ (xs : List RawState) (init y : RawState),
      y ∈ init :: xs → (xs.foldl minRawState init).le y = true
  | [], init, _, hy => List.mem_singleton.mp hy ▸ RawState.le_refl init
  | x :: xs, init, y, hy => by
    simp only [List.foldl_cons]
    have hstep : (minRawState init x).le init = true ∧ (minRawState init x).le x = true := by
      by_cases hle : init.le x = true
      · simp [minRawState, hle]
      · rcases RawState.le_total init x with h1 | h2
        · exact absurd h1 hle
        · simp [minRawState, hle, h2]
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact RawState.le_trans (foldl_minRawState_le xs _ _ List.mem_cons_self) hstep.1
    · rcases List.mem_cons.mp hy' with rfl | hy''
      · exact RawState.le_trans (foldl_minRawState_le xs _ _ List.mem_cons_self) hstep.2
      · exact foldl_minRawState_le xs _ y (List.mem_cons_of_mem _ hy'')

private lemma canonState_mem_orbit (perms : List Perm6) (s : RawState) :
    ∃ g ∈ Perm6.id :: perms, canonState perms s = s.perm g := by
  have hfold : canonState perms s = (perms.map s.perm).foldl minRawState s := by
    simp [canonState, List.foldl_map]
  have hmem := foldl_minRawState_mem (perms.map s.perm) s
  rw [← hfold,
    show s :: perms.map s.perm = (Perm6.id :: perms).map s.perm by simp, List.mem_map] at hmem
  obtain ⟨g, hg, heq⟩ := hmem; exact ⟨g, hg, heq.symm⟩

private lemma canonState_le_orbit (perms : List Perm6) (s : RawState) {g : Perm6}
    (hg : g ∈ Perm6.id :: perms) : (canonState perms s).le (s.perm g) = true := by
  have hfold : canonState perms s = (perms.map s.perm).foldl minRawState s := by
    simp [canonState, List.foldl_map]
  rw [hfold]
  exact foldl_minRawState_le _ _ _
    (by rw [show s :: perms.map s.perm = (Perm6.id :: perms).map s.perm by simp]
        exact List.mem_map_of_mem hg)

/-- Verify that `Perm6.id :: perms` forms a subgroup of row permutations on `{0, ..., m - 1}`
fixing `{m, ..., 5}` and stabilizing the move list `mvs`. -/
@[expose] def checkGroupAndMoves (m : Nat) (perms : List Perm6) (mvs : List ColMove) : Bool :=
  let gAll := Perm6.id :: perms
  perms.all (Perm6.checkValid m) &&
    gAll.all (fun g ↦ gAll.all fun h ↦ gAll.any (· == g.comp h)) &&
    perms.all (fun g ↦ gAll.any fun h ↦ (g.comp h == Perm6.id) && (h.comp g == Perm6.id)) &&
    perms.all (fun g ↦ mvs.all fun mv ↦ mvs.any (· == mv.perm g))

private lemma checkValid_of_mem_gAll {m : Nat} {perms : List Perm6} {mvs : List ColMove}
    (hgrp : checkGroupAndMoves m perms mvs = true) {g : Perm6}
    (hg : g ∈ Perm6.id :: perms) : g.checkValid m = true := by
  simp only [checkGroupAndMoves, Bool.and_eq_true] at hgrp
  exact (List.mem_cons.mp hg).elim (fun h ↦ h ▸ Perm6.checkValid_id m)
    (List.all_eq_true.mp hgrp.1.1.1 g)

private lemma comp_mem_gAll {m : Nat} {perms : List Perm6} {mvs : List ColMove}
    (hgrp : checkGroupAndMoves m perms mvs = true) {g h : Perm6}
    (hg : g ∈ Perm6.id :: perms) (hh : h ∈ Perm6.id :: perms) :
    g.comp h ∈ Perm6.id :: perms := by
  simp only [checkGroupAndMoves, Bool.and_eq_true] at hgrp
  obtain ⟨k, hk, heq⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hgrp.1.1.2 g hg) h hh)
  exact beq_iff_eq.mp heq ▸ hk

private lemma exists_inv_mem_gAll {m : Nat} {perms : List Perm6} {mvs : List ColMove}
    (hgrp : checkGroupAndMoves m perms mvs = true) {g : Perm6} (hg : g ∈ Perm6.id :: perms) :
    ∃ h ∈ Perm6.id :: perms, g.comp h = Perm6.id ∧ h.comp g = Perm6.id := by
  rcases List.mem_cons.mp hg with rfl | hmem
  · exact ⟨Perm6.id, List.mem_cons_self, Perm6.comp_id Perm6.id, Perm6.comp_id Perm6.id⟩
  · simp only [checkGroupAndMoves, Bool.and_eq_true] at hgrp
    obtain ⟨h, hh, heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hgrp.1.2 g hmem)
    simp only [Bool.and_eq_true, beq_iff_eq] at heq; exact ⟨h, hh, heq.1, heq.2⟩

private lemma mv_perm_mem_of_checkGroupAndMoves {m : Nat} {perms : List Perm6} {mvs : List ColMove}
    (hgrp : checkGroupAndMoves m perms mvs = true) {g : Perm6} (hg : g ∈ Perm6.id :: perms)
    {mv : ColMove} (hmv : mv ∈ mvs) : mv.perm g ∈ mvs := by
  rcases List.mem_cons.mp hg with rfl | hmem
  · simpa using hmv
  · simp only [checkGroupAndMoves, Bool.and_eq_true] at hgrp
    obtain ⟨mv', hmv', heq⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hgrp.2 g hmem) mv hmv)
    exact beq_iff_eq.mp heq ▸ hmv'

/-- Orbit invariance of `canonState`: when `checkGroupAndMoves m perms mvs = true`,
`canonState perms (s.perm g) = canonState perms s` for every `g ∈ Perm6.id :: perms`. -/
theorem canonState_perm_eq {m : Nat} {perms : List Perm6} {mvs : List ColMove}
    (hm : m ≤ 6) (hgrp : checkGroupAndMoves m perms mvs = true) (s : RawState)
    {g : Perm6} (hg : g ∈ Perm6.id :: perms) :
    canonState perms (s.perm g) = canonState perms s := by
  refine RawState.le_antisymm ?_ ?_
  · obtain ⟨k, hk, heq⟩ := canonState_mem_orbit perms s
    obtain ⟨g', hg', hinv, _⟩ := exists_inv_mem_gAll hgrp hg
    have hg'k : g'.comp k ∈ Perm6.id :: perms := comp_mem_gAll hgrp hg' hk
    have hrew : (s.perm g).perm (g'.comp k) = s.perm k := by
      rw [← RawState.perm_comp hm (s.perm g) g' (checkValid_of_mem_gAll hgrp hk),
        RawState.perm_comp hm s g (checkValid_of_mem_gAll hgrp hg'), hinv, RawState.perm_id]
    rw [heq, ← hrew]; exact canonState_le_orbit perms (s.perm g) hg'k
  · obtain ⟨h, hh, heq⟩ := canonState_mem_orbit perms (s.perm g)
    rw [heq, RawState.perm_comp hm s g (checkValid_of_mem_gAll hgrp hh)]
    exact canonState_le_orbit perms s (comp_mem_gAll hgrp hg hh)

/-- Quotient transition lemma: if `s` steps via `mv ∈ mvs` (`(s.u2.andNot mv.c2).isZero = true`),
then `canonState perms s` steps via a cost-preserving move `mv' ∈ mvs` to the same canonical
successor `canonState perms (rawStep m s mv)`. -/
theorem exists_canon_step_of_checkGroupAndMoves {m : Nat} {perms : List Perm6} {mvs : List ColMove}
    (hm : m ≤ 6) (hgrp : checkGroupAndMoves m perms mvs = true) (s : RawState) {mv : ColMove}
    (hmv : mv ∈ mvs) (hcov : (s.u2.andNot mv.c2).isZero = true) :
    ∃ mv' ∈ mvs, mv'.cost = mv.cost ∧
      (((canonState perms s).u2).andNot mv'.c2).isZero = true ∧
      canonState perms (rawStep m (canonState perms s) mv') =
        canonState perms (rawStep m s mv) := by
  obtain ⟨g, hg, hcanon⟩ := canonState_mem_orbit perms s
  obtain ⟨g', hg', hinv, _⟩ := exists_inv_mem_gAll hgrp hg
  refine ⟨mv.perm g, mv_perm_mem_of_checkGroupAndMoves hgrp hg hmv,
    ColMove.perm_cost mv g, ?_, ?_⟩
  · rw [hcanon, RawState.perm_u2, ColMove.perm_c2, ← Mask6.andNot_perm,
      Mask6.isZero_perm_of_comp_id hm (checkValid_of_mem_gAll hgrp hg') hinv, hcov]
  · rw [hcanon, ← rawStep_perm hm s mv (checkValid_of_mem_gAll hgrp hg),
      canonState_perm_eq hm hgrp _ hg]

/-! ### 2. Decision-Trie Certificates and Potential / Slack-Congruence Theorems -/

/-- Look up `x : RawState` in `trie` (`false` takes the left branch, `true` takes the right
branch). -/
@[expose] def StateTrie.lookup : StateTrie → RawState → AutoState
  | .leaf a, _ => a
  | .branch bit l r, x => if x.getBit bit then r.lookup x else l.lookup x

/-- Evaluate boolean predicate `P` at every leaf of `trie`. -/
@[expose] def StateTrie.all (P : AutoState → Bool) : StateTrie → Bool
  | .leaf a => P a
  | .branch _ l r => l.all P && r.all P

@[simp] theorem StateTrie.all_leaf (P : AutoState → Bool) (a : AutoState) :
    (StateTrie.leaf a).all P = P a := rfl
@[simp] theorem StateTrie.all_branch (P : AutoState → Bool) (bit : Nat) (l r : StateTrie) :
    (StateTrie.branch bit l r).all P = (l.all P && r.all P) := rfl

/-- Combine verified left and right sub-tries into a verified branch node without re-evaluating
leaves. -/
theorem StateTrie.all_branch_of_eq_true {P : AutoState → Bool} {bit : Nat} {l r : StateTrie}
    (hl : l.all P = true) (hr : r.all P = true) :
    (StateTrie.branch bit l r).all P = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

/-- If `trie.all P = true`, then `P (trie.lookup x) = true` for every `x : RawState`. -/
theorem StateTrie.lookup_of_all {P : AutoState → Bool} {trie : StateTrie}
    (h : trie.all P = true) (x : RawState) : P (trie.lookup x) = true := by
  induction trie with
  | leaf a => exact h
  | branch bit l r ihl ihr =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    cases hbit : x.getBit bit <;> simp [StateTrie.lookup, hbit, ihl hl, ihr hr]

private lemma StateTrie.all_mono {P Q : AutoState → Bool} (hPQ : ∀ a, P a = true → Q a = true) :
    ∀ t : StateTrie, t.all P = true → t.all Q = true
  | .leaf a, h => hPQ a h
  | .branch _ l r, h =>
    let ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    Bool.and_eq_true_iff.mpr ⟨StateTrie.all_mono hPQ l hl, StateTrie.all_mono hPQ r hr⟩

/-- Verify that `fullTrie` contains the canonicalized root state `canonState perms (rawRoot m)`. -/
@[expose] def checkAutoRoot (m : Nat) (perms : List Perm6) (fullTrie : StateTrie) : Bool :=
  let r := canonState perms (rawRoot m)
  (fullTrie.lookup r).raw == r

/-- Verify that every valid transition from `u` lands in `fullTrie` and satisfies the amortized
potential inequality `B + v.phi ≤ A * mv.cost + u.phi`. -/
@[expose] def checkAutoTransPure (m A B : Nat) (perms : List Perm6) (mvs : List ColMove)
    (fullTrie : StateTrie) (u : AutoState) : Bool :=
  mvs.all fun mv ↦
    if !(u.raw.u2.andNot mv.c2).isZero then true
    else
      let nxt := canonState perms (rawStep m u.raw mv)
      let v := fullTrie.lookup nxt
      (v.raw == nxt) && Nat.ble (B + v.phi) (A * mv.cost + u.phi)

/-- Verify that every valid transition from `u` lands in `fullTrie`, satisfies
`B + v.phi ≤ A * mv.cost + u.phi`, and whenever its transition slack
`sl := A * mv.cost + u.phi - (B + v.phi)` is at most `S_max`, either strictly decreases `lvl`
or preserves `lvl` while advancing `th` by `1 + K * sl` modulo `p`. -/
@[expose] def checkAutoTrans (m A B S_max p K : Nat) (perms : List Perm6) (mvs : List ColMove)
    (fullTrie : StateTrie) (u : AutoState) : Bool :=
  mvs.all fun mv ↦
    if !(u.raw.u2.andNot mv.c2).isZero then true
    else
      let nxt := canonState perms (rawStep m u.raw mv)
      let v := fullTrie.lookup nxt
      (v.raw == nxt) && Nat.ble (B + v.phi) (A * mv.cost + u.phi) &&
        (let sl := A * mv.cost + u.phi - (B + v.phi)
         if Nat.ble sl S_max then
           Nat.blt v.lvl u.lvl || ((v.lvl == u.lvl) && ((u.th + 1 + K * sl) % p == v.th % p))
         else true)

private lemma checkAutoTransPure_of_checkAutoTrans {m A B S_max p K : Nat} {perms : List Perm6}
    {mvs : List ColMove} {fullTrie : StateTrie} {u : AutoState}
    (h : checkAutoTrans m A B S_max p K perms mvs fullTrie u = true) :
    checkAutoTransPure m A B perms mvs fullTrie u = true := by
  rw [checkAutoTransPure, List.all_eq_true]; intro mv hmv
  have hmv' := List.all_eq_true.mp h mv hmv
  dsimp only at hmv' ⊢
  cases hcov : (u.raw.u2.andNot mv.c2).isZero
  · simp
  · simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hmv' ⊢
    exact hmv'.1

private lemma lookup_raw_step_of_pure {m A B : Nat} {perms : List Perm6} {mvs : List ColMove}
    {fullTrie : StateTrie} (hm : m ≤ 6) (hgrp : checkGroupAndMoves m perms mvs = true)
    (htrans : fullTrie.all (checkAutoTransPure m A B perms mvs fullTrie) = true)
    {s : RawState} (hs : (fullTrie.lookup (canonState perms s)).raw = canonState perms s)
    {mv : ColMove} (hmv : mv ∈ mvs) (hcov : (s.u2.andNot mv.c2).isZero = true) :
    (fullTrie.lookup (canonState perms (rawStep m s mv))).raw =
      canonState perms (rawStep m s mv) := by
  obtain ⟨mv', hmv', _, hcov', hstep⟩ := exists_canon_step_of_checkGroupAndMoves hm hgrp s hmv hcov
  have hmv_ok := List.all_eq_true.mp (StateTrie.lookup_of_all htrans (canonState perms s)) mv' hmv'
  dsimp only at hmv_ok; rw [hs, hcov'] at hmv_ok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hmv_ok
  exact hstep ▸ hmv_ok.1

private lemma lookup_raw_rawStateAt {m n A B : ℕ} [NeZero n] {perms : List Perm6}
    {mvs : List ColMove} {fullTrie : StateTrie} {mvSeq : Fin n → ColMove}
    (hm : m ≤ 6) (hgrp : checkGroupAndMoves m perms mvs = true)
    (hroot : checkAutoRoot m perms fullTrie = true)
    (htrans : fullTrie.all (checkAutoTransPure m A B perms mvs fullTrie) = true)
    (hmv : ∀ j : Fin n, mvSeq j ∈ mvs) (j : Fin n) :
    (fullTrie.lookup (canonState perms (rawStateAt m mvSeq j))).raw =
      canonState perms (rawStateAt m mvSeq j) := by
  have hw0 : (fullTrie.lookup (canonState perms (rawRoot m))).raw =
      canonState perms (rawRoot m) := beq_iff_eq.mp hroot
  have hw1 := lookup_raw_step_of_pure hm hgrp htrans hw0 (hmv (j - 4)) (by simp [rawRoot])
  have hw2 := lookup_raw_step_of_pure hm hgrp htrans hw1 (hmv (j - 3)) (by simp [rawRoot, rawStep])
  have hw3 := lookup_raw_step_of_pure hm hgrp htrans hw2 (hmv (j - 2)) (by simp [rawRoot, rawStep])
  exact lookup_raw_step_of_pure hm hgrp htrans hw3 (hmv (j - 1)) (by simp [rawRoot, rawStep])

private lemma sum_shift_one_fin {n : ℕ} [NeZero n] (g : Fin n → ℕ) :
    ∑ j : Fin n, g (j + 1) = ∑ j : Fin n, g j :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin n)) g

private lemma sum_mvSeq_cost_le {m n : ℕ} {G : SimpleGraph (Fin m)} {f : Fin m × Fin n → ℕ}
    {mvSeq : Fin n → ColMove}
    (hcost : broadcastCost f = (G □ cycleGraph n).limitedBroadcastDomNum 2)
    (hle : ∀ j : Fin n, (mvSeq j).cost ≤ ∑ r : Fin m, f (r, j)) :
    ∑ j : Fin n, (mvSeq j).cost ≤ (G □ cycleGraph n).limitedBroadcastDomNum 2 := by
  calc ∑ j : Fin n, (mvSeq j).cost
      ≤ ∑ j : Fin n, ∑ i : Fin m, f (i, j) := Finset.sum_le_sum fun j _ ↦ hle j
    _ = ∑ i : Fin m, ∑ j : Fin n, f (i, j) := Finset.sum_comm
    _ = broadcastCost f := by rw [broadcastCost_def, Fintype.sum_prod_type]
    _ = (G □ cycleGraph n).limitedBroadcastDomNum 2 := hcost

private lemma mod_eq_zero_of_add_mod_eq {p t x : ℕ} (hp : 0 < p) (h : (t + x) % p = t % p) :
    x % p = 0 := by
  have ht : t % p < p := Nat.mod_lt t hp
  have hx : x % p < p := Nat.mod_lt x hp
  have hsum : (t % p + x % p) % p = t % p := by rwa [← Nat.add_mod]
  by_cases hlt : t % p + x % p < p
  · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
  · have hsub : (t % p + x % p) % p = t % p + x % p - p := by
      have heq : t % p + x % p = (t % p + x % p - p) + p := by omega
      conv_lhs => rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hsum; omega

/-- Certified potential-charging lower bound: if `fullTrie` passes `checkAutoRoot` and
`checkAutoTransPure` for `(m, A, B, perms, mvs)`, then
`B * n ≤ A * (G □ cycleGraph n).limitedBroadcastDomNum 2` for every `1 ≤ n`. -/
theorem automaton_cost_mul_ge {m n A B : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {adj : ℕ → ℕ → Bool} {perms : List Perm6} {mvs : List ColMove} {fullTrie : StateTrie}
    (hm1 : 1 ≤ m) (hm6 : m ≤ 6) (hn : 1 ≤ n)
    (hadj : checkAdjMatch G adj = true)
    (hpareto : ∀ b0 : Fin 3, checkParetoCoversAllCols m adj mvs b0 = true)
    (hgrp : checkGroupAndMoves m perms mvs = true)
    (hroot : checkAutoRoot m perms fullTrie = true)
    (htrans : fullTrie.all (checkAutoTransPure m A B perms mvs fullTrie) = true) :
    B * n ≤ A * (G □ cycleGraph n).limitedBroadcastDomNum 2 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f, mvSeq, hf, hcost, hseq⟩ :=
    exists_colMove_seq_of_checkParetoCoversAllCols hm1 hm6 hadj hpareto
  let r : Fin n → RawState := fun j ↦ canonState perms (rawStateAt m mvSeq j)
  let u : Fin n → AutoState := fun j ↦ fullTrie.lookup (r j)
  have hu_raw : ∀ j : Fin n, (u j).raw = r j :=
    lookup_raw_rawStateAt hm6 hgrp hroot htrans (fun j ↦ (hseq j).1)
  have hstep_ineq : ∀ j : Fin n, B + (u (j + 1)).phi ≤ A * (mvSeq j).cost + (u j).phi := fun j ↦ by
    have hcov := rawStateAt_u2_andNot_isZero hm6 hadj hf
      (fun i ↦ (hseq i).2.2.1) (fun i ↦ (hseq i).2.2.2.1) (fun i ↦ (hseq i).2.2.2.2) j
    obtain ⟨mv', hmv', hcost', hcov', hcanon_step⟩ :=
      exists_canon_step_of_checkGroupAndMoves hm6 hgrp (rawStateAt m mvSeq j) (hseq j).1 hcov
    rw [rawStep_rawStateAt] at hcanon_step
    have hall := List.all_eq_true.mp (StateTrie.lookup_of_all htrans (r j)) mv' hmv'
    dsimp only at hall
    have hnxt : canonState perms (rawStep m (r j) mv') = r (j + 1) := hcanon_step
    rw [hu_raw j, hcov', hnxt, hcost'] at hall
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hall
    exact hall.2
  have hsum_ineq : ∑ j : Fin n, (B + (u (j + 1)).phi) ≤
      ∑ j : Fin n, (A * (mvSeq j).cost + (u j).phi) :=
    Finset.sum_le_sum fun j _ ↦ hstep_ineq j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_shift_one_fin (fun j ↦ (u j).phi),
    ← Finset.mul_sum] at hsum_ineq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_comm n B] at hsum_ineq
  have hbn : B * n ≤ A * ∑ j : Fin n, (mvSeq j).cost := by omega
  exact hbn.trans (Nat.mul_le_mul_left A (sum_mvSeq_cost_le hcost fun j ↦ (hseq j).2.1))

/-- Certified potential and modular slack-congruence theorem: if `fullTrie` passes `checkAutoRoot`
and `checkAutoTrans` for `(m, A, B, S_max, p, K, perms, mvs)` with `0 < p`, then there exist
`c ≤ (G □ cycleGraph n).limitedBroadcastDomNum 2` and `totalSlack : ℕ` such that
`A * c = B * n + totalSlack` and `(totalSlack ≤ S_max → (n + K * totalSlack) % p = 0)`. -/
theorem exists_automaton_slack_congr {m n A B S_max p K : ℕ} {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] {adj : ℕ → ℕ → Bool} {perms : List Perm6} {mvs : List ColMove}
    {fullTrie : StateTrie}
    (hm1 : 1 ≤ m) (hm6 : m ≤ 6) (hn : 1 ≤ n) (hp : 0 < p)
    (hadj : checkAdjMatch G adj = true)
    (hpareto : ∀ b0 : Fin 3, checkParetoCoversAllCols m adj mvs b0 = true)
    (hgrp : checkGroupAndMoves m perms mvs = true)
    (hroot : checkAutoRoot m perms fullTrie = true)
    (htrans : fullTrie.all (checkAutoTrans m A B S_max p K perms mvs fullTrie) = true) :
    ∃ c totalSlack : ℕ,
      c ≤ (G □ cycleGraph n).limitedBroadcastDomNum 2 ∧
      A * c = B * n + totalSlack ∧
      (totalSlack ≤ S_max → (n + K * totalSlack) % p = 0) := by
  have : NeZero n := ⟨by omega⟩
  have hpure := StateTrie.all_mono (fun _ ↦ checkAutoTransPure_of_checkAutoTrans) fullTrie htrans
  obtain ⟨f, mvSeq, hf, hcost, hseq⟩ :=
    exists_colMove_seq_of_checkParetoCoversAllCols hm1 hm6 hadj hpareto
  let r : Fin n → RawState := fun j ↦ canonState perms (rawStateAt m mvSeq j)
  let u : Fin n → AutoState := fun j ↦ fullTrie.lookup (r j)
  have hu_raw : ∀ j : Fin n, (u j).raw = r j :=
    lookup_raw_rawStateAt hm6 hgrp hroot hpure (fun j ↦ (hseq j).1)
  let sl : Fin n → ℕ := fun j ↦ A * (mvSeq j).cost + (u j).phi - (B + (u (j + 1)).phi)
  have hstep : ∀ j : Fin n,
      B + (u (j + 1)).phi ≤ A * (mvSeq j).cost + (u j).phi ∧
      (sl j ≤ S_max →
        (u (j + 1)).lvl < (u j).lvl ∨
          ((u (j + 1)).lvl = (u j).lvl ∧
            ((u j).th + 1 + K * sl j) % p = (u (j + 1)).th % p)) := fun j ↦ by
    have hcov := rawStateAt_u2_andNot_isZero hm6 hadj hf
      (fun i ↦ (hseq i).2.2.1) (fun i ↦ (hseq i).2.2.2.1) (fun i ↦ (hseq i).2.2.2.2) j
    obtain ⟨mv', hmv', hcost', hcov', hcanon_step⟩ :=
      exists_canon_step_of_checkGroupAndMoves hm6 hgrp (rawStateAt m mvSeq j) (hseq j).1 hcov
    rw [rawStep_rawStateAt] at hcanon_step
    have hall := List.all_eq_true.mp (StateTrie.lookup_of_all htrans (r j)) mv' hmv'
    dsimp only at hall
    have hnxt : canonState perms (rawStep m (r j) mv') = r (j + 1) := hcanon_step
    rw [hu_raw j, hcov', hnxt, hcost'] at hall
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq,
      beq_iff_eq] at hall
    refine ⟨hall.1.2, fun hsl ↦ ?_⟩
    have hphase := hall.2
    dsimp only [sl, u] at hsl
    simp only [hsl, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq,
      beq_iff_eq] at hphase
    exact hphase
  let c : ℕ := ∑ j : Fin n, (mvSeq j).cost
  let totalSlack : ℕ := ∑ j : Fin n, sl j
  have htel : ∑ j : Fin n, (A * (mvSeq j).cost + (u j).phi) =
      ∑ j : Fin n, (B + (u (j + 1)).phi + sl j) :=
    Finset.sum_congr rfl fun j _ ↦ by have := (hstep j).1; dsimp [sl]; omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_shift_one_fin (fun j ↦ (u j).phi)] at htel
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_comm n B] at htel
  have hAc : A * c = B * n + totalSlack := by dsimp [c, totalSlack] at htel ⊢; omega
  refine ⟨c, totalSlack, sum_mvSeq_cost_le hcost (fun j ↦ (hseq j).2.1), hAc, fun htot_le ↦ ?_⟩
  have hsl_le : ∀ j : Fin n, sl j ≤ S_max := fun j ↦
    (Finset.single_le_sum (f := sl) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans htot_le
  have hlvl_le : ∀ j : Fin n, (u (j + 1)).lvl ≤ (u j).lvl := fun j ↦ by
    rcases (hstep j).2 (hsl_le j) with hlt | ⟨heq, _⟩ <;> omega
  have hlvl_eq : ∀ j : Fin n, (u (j + 1)).lvl = (u j).lvl := fun j ↦ by
    by_contra hne
    have hsum_lt : ∑ i : Fin n, (u (i + 1)).lvl < ∑ i : Fin n, (u i).lvl :=
      Finset.sum_lt_sum (fun i _ ↦ hlvl_le i)
        ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hlvl_le j) hne⟩
    rw [sum_shift_one_fin (fun i ↦ (u i).lvl)] at hsum_lt; exact lt_irrefl _ hsum_lt
  have hth_mod : ∀ j : Fin n, ((u j).th + 1 + K * sl j) % p = (u (j + 1)).th % p := fun j ↦
    ((hstep j).2 (hsl_le j)).elim (fun hlt ↦ absurd (hlvl_eq j) (ne_of_lt hlt)) And.right
  have hsum_mod : (∑ j : Fin n, ((u j).th + 1 + K * sl j)) % p =
      (∑ j : Fin n, (u (j + 1)).th) % p := by
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    exact congrArg (· % p) (Finset.sum_congr rfl fun j _ ↦ hth_mod j)
  have hsum_lhs : ∑ j : Fin n, ((u j).th + 1 + K * sl j) =
      (∑ j : Fin n, (u j).th) + (n + K * totalSlack) := by
    calc ∑ j : Fin n, ((u j).th + 1 + K * sl j)
        = ∑ j : Fin n, ((u j).th + (1 + K * sl j)) := Finset.sum_congr rfl fun _ _ ↦ by omega
      _ = (∑ j : Fin n, (u j).th) + ∑ j : Fin n, (1 + K * sl j) := Finset.sum_add_distrib
      _ = (∑ j : Fin n, (u j).th) + (n + K * totalSlack) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [totalSlack]
  rw [hsum_lhs, sum_shift_one_fin (fun j ↦ (u j).th)] at hsum_mod
  exact mod_eq_zero_of_add_mod_eq hp hsum_mod

/-! ### 3. Certified Instantiation on Three-Row Tori -/

section ThreeRowTorusExample

private def exM0 : Mask6 := ⟨false, false, false, false, false, false⟩
private def exM1 : Mask6 := ⟨true, false, false, false, false, false⟩
private def exM2 : Mask6 := ⟨false, true, false, false, false, false⟩
private def exM3 : Mask6 := ⟨true, true, false, false, false, false⟩
private def exM4 : Mask6 := ⟨false, false, true, false, false, false⟩
private def exM5 : Mask6 := ⟨true, false, true, false, false, false⟩
private def exM6 : Mask6 := ⟨false, true, true, false, false, false⟩
private def exM7 : Mask6 := ⟨true, true, true, false, false, false⟩

private def exAdjC3 (i j : Nat) : Bool := Nat.blt i 3 && Nat.blt j 3 && (i != j)

private def exPermsC3 : List Perm6 :=
  [⟨0, 2, 1, 3, 4, 5⟩, ⟨1, 0, 2, 3, 4, 5⟩, ⟨1, 2, 0, 3, 4, 5⟩,
   ⟨2, 0, 1, 3, 4, 5⟩, ⟨2, 1, 0, 3, 4, 5⟩]

private def exMovesC3 : List ColMove :=
  [⟨exM0, exM0, exM0, 0⟩,
   ⟨exM7, exM4, exM0, 1⟩, ⟨exM7, exM2, exM0, 1⟩, ⟨exM7, exM1, exM0, 1⟩,
   ⟨exM7, exM7, exM4, 2⟩, ⟨exM7, exM7, exM2, 2⟩, ⟨exM7, exM7, exM1, 2⟩,
   ⟨exM7, exM7, exM6, 4⟩, ⟨exM7, exM7, exM5, 4⟩, ⟨exM7, exM7, exM3, 4⟩,
   ⟨exM7, exM7, exM7, 6⟩]

private def exTrieC3 : StateTrie :=
  .branch 2
    (.branch 14
      (.branch 19
        (.branch 20 (.leaf ⟨⟨exM0, exM0, exM0, exM0⟩, 4, 6, 0⟩)
          (.leaf ⟨⟨exM0, exM0, exM0, exM4⟩, 4, 10, 0⟩))
        (.branch 18 (.leaf ⟨⟨exM0, exM0, exM0, exM6⟩, 2, 4, 0⟩)
          (.leaf ⟨⟨exM0, exM0, exM0, exM7⟩, 2, 5, 0⟩)))
      (.branch 12
        (.branch 13 (.leaf ⟨⟨exM0, exM0, exM4, exM7⟩, 2, 9, 0⟩)
          (.leaf ⟨⟨exM0, exM0, exM6, exM7⟩, 0, 2, 0⟩))
        (.leaf ⟨⟨exM0, exM0, exM7, exM7⟩, 0, 0, 0⟩)))
    (.branch 0
      (.branch 13
        (.branch 1 (.leaf ⟨⟨exM4, exM0, exM0, exM0⟩, 4, 4, 2⟩)
          (.leaf ⟨⟨exM6, exM0, exM0, exM0⟩, 6, 11, 0⟩))
        (.branch 12 (.leaf ⟨⟨exM4, exM0, exM2, exM0⟩, 3, 3, 0⟩)
          (.leaf ⟨⟨exM4, exM0, exM3, exM0⟩, 3, 1, 0⟩)))
      (.branch 7
        (.branch 8 (.leaf ⟨⟨exM7, exM0, exM0, exM0⟩, 6, 7, 0⟩)
          (.leaf ⟨⟨exM7, exM4, exM0, exM0⟩, 6, 4, 1⟩))
        (.branch 6 (.leaf ⟨⟨exM7, exM6, exM0, exM0⟩, 8, 12, 0⟩)
          (.leaf ⟨⟨exM7, exM7, exM0, exM0⟩, 8, 8, 0⟩))))

private lemma ex_adj_ok : checkAdjMatch (cycleGraph 3) exAdjC3 = true := by decide
private lemma ex_pareto_0 : checkParetoCoversAllCols 3 exAdjC3 exMovesC3 0 = true := by decide
private lemma ex_pareto_1 : checkParetoCoversAllCols 3 exAdjC3 exMovesC3 1 = true := by decide
private lemma ex_pareto_2 : checkParetoCoversAllCols 3 exAdjC3 exMovesC3 2 = true := by decide
private lemma ex_grp_ok : checkGroupAndMoves 3 exPermsC3 exMovesC3 = true := by decide
private lemma ex_root_ok : checkAutoRoot 3 exPermsC3 exTrieC3 = true := by decide
private lemma ex_trans_pure_ok :
    exTrieC3.all (checkAutoTransPure 3 3 2 exPermsC3 exMovesC3 exTrieC3) = true := by decide
private lemma ex_trans_slack_ok :
    exTrieC3.all (checkAutoTrans 3 3 2 0 3 0 exPermsC3 exMovesC3 exTrieC3) = true := by decide

private theorem ex_cycleGraph_three_mul_ge {n : ℕ} (hn : 1 ≤ n) :
    2 * n ≤ 3 * (cycleGraph 3 □ cycleGraph n).limitedBroadcastDomNum 2 :=
  automaton_cost_mul_ge (by decide) (by decide) hn ex_adj_ok
    (forall_checkParetoCoversAllCols ex_pareto_0 ex_pareto_1 ex_pareto_2)
    ex_grp_ok ex_root_ok ex_trans_pure_ok

private theorem ex_cycleGraph_three_slack_congr {n : ℕ} (hn : 1 ≤ n) :
    ∃ c totalSlack : ℕ,
      c ≤ (cycleGraph 3 □ cycleGraph n).limitedBroadcastDomNum 2 ∧
      3 * c = 2 * n + totalSlack ∧
      (totalSlack ≤ 0 → (n + 0 * totalSlack) % 3 = 0) :=
  exists_automaton_slack_congr (by decide) (by decide) hn (by decide) ex_adj_ok
    (forall_checkParetoCoversAllCols ex_pareto_0 ex_pareto_1 ex_pareto_2)
    ex_grp_ok ex_root_ok ex_trans_slack_ok

end ThreeRowTorusExample

end Papers.arxiv_2110_08943

end
