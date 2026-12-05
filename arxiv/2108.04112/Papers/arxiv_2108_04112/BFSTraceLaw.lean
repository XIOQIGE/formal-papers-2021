module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.SubtreeMachine
public import Papers.arxiv_2108_04112.SpreadingRepair

/-!
# Pure BFS Trace Completeness and Exact Trajectory Law on `LazyBranchingSample`

This module connects the finite pure BFS queue machine (`BFSSeqState`, `bfsStep`, `runBFSTrace`)
to `LazyBranchingSample d` and `lazyBranchingMeasure d ν_crit`, proving:
1. Deterministic completeness (`bfsTraceFromSample_reached_of_mem`): whenever a branching sample
   has an alive node `u` at depth `T_2 ≥ 1` with `lazyNodePos s u = v`, `1 ≤ s.1 u`, and
   `ulamHarrisBallSize s.1 T_2 < L_cap`, `L_cap` steps of BFS reach `reached = true`.
2. Finite canonical history decomposition (`bfsHist`, `bfsAccRun`, `bfsHistWeight`,
   `bfsSampleCyl`): exact cylinder-weight representation of
   `P_tree.real {s | (bfsTraceFromSample T_2 v s n).reached = true}` and its lower bound from
   `critical_thinned_subtree_window_lower`.

## Main declarations

- `Papers.arxiv_2108_04112.bfsHeadWord`, `Papers.arxiv_2108_04112.bfsTraceFromSample`,
  `Papers.arxiv_2108_04112.bfsTraceFromSample_reached_of_mem`.
- `Papers.arxiv_2108_04112.stepAlphabet`, `Papers.arxiv_2108_04112.bfsAcc`,
  `Papers.arxiv_2108_04112.bfsAccRun`, `Papers.arxiv_2108_04112.bfsHist`,
  `Papers.arxiv_2108_04112.bfsHistWeight`, `Papers.arxiv_2108_04112.bfsSampleCyl`,
  `Papers.arxiv_2108_04112.sum_bfsHistWeight_reached_ge`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal

/-! ### 1. Deterministic BFS Completeness on `LazyBranchingSample` -/

section BFSCompleteness

/-- Active Ulam–Harris word at the head of `bfs.rolloverGen.q_cur` (or `[]` if empty). -/
def bfsHeadWord {d : ℕ} (bfs : BFSSeqState d) : List ℕ :=
  match bfs.rolloverGen.q_cur with
  | (u, _) :: _ => u
  | [] => []

theorem bfsHeadWord_def {d : ℕ} (bfs : BFSSeqState d) :
    bfsHeadWord bfs =
      match bfs.rolloverGen.q_cur with | (u, _) :: _ => u | [] => [] := by rfl

/-- Stepwise BFS sequence obtained by querying `s : LazyBranchingSample d` at `bfsHeadWord`. -/
def bfsTraceFromSample {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (s : LazyBranchingSample d) :
    ℕ → BFSSeqState d
  | 0 => BFSSeqState.init d
  | t + 1 =>
    let bfs := bfsTraceFromSample T_2 v s t
    let u := bfsHeadWord bfs
    bfsStep T_2 v (s.1 u, s.2 u) bfs

@[simp]
theorem bfsTraceFromSample_zero {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ)
    (s : LazyBranchingSample d) :
    bfsTraceFromSample T_2 v s 0 = BFSSeqState.init d := by rfl

theorem bfsTraceFromSample_succ {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ)
    (s : LazyBranchingSample d) (t : ℕ) :
    bfsTraceFromSample T_2 v s (t + 1) =
      let bfs := bfsTraceFromSample T_2 v s t
      bfsStep T_2 v (s.1 (bfsHeadWord bfs), s.2 (bfsHeadWord bfs)) bfs := by rfl

private structure BFSSampleInv {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ)
    (s : LazyBranchingSample d) (bfs : BFSSeqState d) (popped : Finset (List ℕ)) : Prop where
  gen_le : bfs.gen ≤ T_2
  popped_sub : popped ⊆ ProbabilityTheory.ulamHarrisBallFinset s.1 T_2
  popped_len_le : ∀ w ∈ popped, w.length ≤ bfs.gen
  cur_nodup : (bfs.q_cur.map Prod.fst).Nodup
  next_nodup : (bfs.q_next.map Prod.fst).Nodup
  cur_spec : ∀ p ∈ bfs.q_cur, p.1 ∈ ProbabilityTheory.ulamHarrisGenFinset s.1 bfs.gen ∧
    (p.1 = [] ∧ p.2 = 0 ∨ p.1 ≠ [] ∧ p.2 = lazyNodePos s p.1.dropLast)
  next_spec : ∀ p ∈ bfs.q_next,
    p.1 ∈ ProbabilityTheory.ulamHarrisGenFinset s.1 (bfs.gen + 1) ∧
    p.1 ≠ [] ∧ p.2 = lazyNodePos s p.1.dropLast ∧ p.1.dropLast ∈ popped
  not_reached_cov : bfs.reached = false →
    (∀ u ∈ ProbabilityTheory.ulamHarrisGenFinset s.1 bfs.gen,
      (u ∈ popped ↔ u ∉ bfs.q_cur.map Prod.fst)) ∧
    (∀ u ∈ ProbabilityTheory.ulamHarrisGenFinset s.1 (bfs.gen + 1),
      (u ∈ bfs.q_next.map Prod.fst ↔ u.dropLast ∈ popped))
  not_reached_popped : bfs.reached = false → 1 ≤ T_2 →
    ∀ u ∈ popped, u.length = T_2 → 1 ≤ s.1 u → lazyNodePos s u ≠ v

private def bfsPoppedSet {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (s : LazyBranchingSample d) :
    ℕ → Finset (List ℕ)
  | 0 => ∅
  | t + 1 =>
    let bfs := bfsTraceFromSample T_2 v s t
    if bfs.done T_2 then bfsPoppedSet T_2 v s t
    else insert (bfsHeadWord bfs) (bfsPoppedSet T_2 v s t)

private lemma mem_ulamHarrisGenFinset_snoc_iff {ω : List ℕ → ℕ} {u : List ℕ} {g j : ℕ}
    (hu : u ∈ ProbabilityTheory.ulamHarrisGenFinset ω g) :
    u ++ [j] ∈ ProbabilityTheory.ulamHarrisGenFinset ω (g + 1) ↔ j < ω u := by
  rw [ProbabilityTheory.mem_ulamHarrisGenFinset] at hu ⊢
  rw [List.length_append, List.length_singleton, hu.1, ProbabilityTheory.ulamHarrisAlive_snoc,
    hu.2, Bool.true_and, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

private lemma dropLast_snoc_eq {α : Type*} (l : List α) (a : α) : (l ++ [a]).dropLast = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases tl with
    | nil => rfl
    | cons _ _ => exact congrArg (hd :: ·) ih

private lemma dropLast_mem_ulamHarrisGenFinset {ω : List ℕ → ℕ} {g : ℕ} {w : List ℕ}
    (hw : w ∈ ProbabilityTheory.ulamHarrisGenFinset ω (g + 1)) :
    w.dropLast ∈ ProbabilityTheory.ulamHarrisGenFinset ω g ∧ w = w.dropLast ++ [w.getLast (by
      rw [ProbabilityTheory.mem_ulamHarrisGenFinset] at hw
      exact List.ne_nil_of_length_eq_add_one hw.1)] ∧
      w.getLast (by
        rw [ProbabilityTheory.mem_ulamHarrisGenFinset] at hw
        exact List.ne_nil_of_length_eq_add_one hw.1) < ω w.dropLast := by
  rw [ProbabilityTheory.mem_ulamHarrisGenFinset] at hw
  have hne : w ≠ [] := List.ne_nil_of_length_eq_add_one hw.1
  have hspl : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
  have hlen : w.dropLast.length = g := by rw [List.length_dropLast, hw.1]; simp
  have hal := hw.2
  rw [← hspl, ProbabilityTheory.ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq] at hal
  exact ⟨ProbabilityTheory.mem_ulamHarrisGenFinset.mpr ⟨hlen, hal.1⟩, hspl.symm, hal.2⟩

private lemma bfsSampleInv_step {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ)
    (s : LazyBranchingSample d) (t : ℕ) :
    BFSSampleInv T_2 v s (bfsTraceFromSample T_2 v s t) (bfsPoppedSet T_2 v s t) := by
  induction t with
  | zero =>
    rw [bfsTraceFromSample_zero, BFSSeqState.init_def]
    refine
      { gen_le := Nat.zero_le _
        popped_sub := Finset.empty_subset _
        popped_len_le := fun _ h ↦ by simp [bfsPoppedSet] at h
        cur_nodup := by simp
        next_nodup := by simp
        cur_spec := fun p hp ↦ by
          simp only [List.mem_singleton] at hp
          subst hp; exact ⟨by simp, .inl ⟨rfl, rfl⟩⟩
        next_spec := fun p hp ↦ by simp at hp
        not_reached_cov := fun _ ↦ ⟨fun u hu ↦ by
            simp only [ProbabilityTheory.ulamHarrisGenFinset_zero, Finset.mem_singleton] at hu
            subst hu; simp [bfsPoppedSet],
          fun u hu ↦ by
            simp [bfsPoppedSet]⟩
        not_reached_popped := fun _ _ u hu ↦ by simp [bfsPoppedSet] at hu }
  | succ t ih =>
    rw [bfsTraceFromSample_succ, bfsStep_def]; dsimp only [bfsPoppedSet]
    set bfs := bfsTraceFromSample T_2 v s t
    set popped := bfsPoppedSet T_2 v s t
    by_cases hdone : bfs.done T_2 = true
    · simp only [hdone, ↓reduceIte]; exact ih
    have hdone_f : bfs.done T_2 = false := Bool.eq_false_iff.mpr hdone
    simp only [hdone_f, Bool.false_eq_true, ↓reduceIte]
    have hr_old : bfs.reached = false := by
      by_contra h
      have ht := Bool.eq_true_of_not_eq_false h
      have hd : bfs.done T_2 = true := by simp [BFSSeqState.done_def, ht]
      simp [hd] at hdone_f
    obtain ⟨hgen_le, hpop_sub, hpop_len, hcur_nd, hnext_nd, hcur_sp, hnext_sp, hcov, hpop_nr⟩ := ih
    obtain ⟨hcov_c, hcov_n⟩ := hcov hr_old
    have hnot_empty : ¬ (bfs.q_cur.isEmpty ∧ bfs.q_next.isEmpty) := fun h ↦ by
      have := hdone_f; simp [BFSSeqState.done_def, h.1, h.2] at this
    have hnot_end : ¬ (T_2 ≤ bfs.gen ∧ bfs.q_cur.isEmpty) := fun h ↦ by
      have := hdone_f; simp [BFSSeqState.done_def, h.1, h.2] at this
    have hroll_inv : bfs.rolloverGen.gen ≤ T_2 ∧ (bfs.rolloverGen.q_cur.map Prod.fst).Nodup ∧
        (bfs.rolloverGen.q_next.map Prod.fst).Nodup ∧ bfs.rolloverGen.q_cur ≠ [] ∧
        bfs.rolloverGen.reached = false ∧
        (∀ w ∈ popped, w.length ≤ bfs.rolloverGen.gen) ∧
        (∀ p ∈ bfs.rolloverGen.q_cur, p.1 ∈ ProbabilityTheory.ulamHarrisGenFinset s.1
            bfs.rolloverGen.gen ∧
          (p.1 = [] ∧ p.2 = 0 ∨ p.1 ≠ [] ∧ p.2 = lazyNodePos s p.1.dropLast)) ∧
        (∀ p ∈ bfs.rolloverGen.q_next,
          p.1 ∈ ProbabilityTheory.ulamHarrisGenFinset s.1 (bfs.rolloverGen.gen + 1) ∧
          p.1 ≠ [] ∧ p.2 = lazyNodePos s p.1.dropLast ∧ p.1.dropLast ∈ popped) ∧
        (∀ u ∈ ProbabilityTheory.ulamHarrisGenFinset s.1 bfs.rolloverGen.gen,
          (u ∈ popped ↔ u ∉ bfs.rolloverGen.q_cur.map Prod.fst)) ∧
        (∀ u ∈ ProbabilityTheory.ulamHarrisGenFinset s.1 (bfs.rolloverGen.gen + 1),
          (u ∈ bfs.rolloverGen.q_next.map Prod.fst ↔ u.dropLast ∈ popped)) := by
      rw [BFSSeqState.rolloverGen_def]
      split_ifs with hr
      · have hgen_lt : bfs.gen < T_2 := by
          by_contra! hle
          exact hnot_end ⟨hle, List.isEmpty_iff.mpr hr.1⟩
        refine ⟨by dsimp only; omega, hnext_nd, by simp, hr.2, hr_old,
          fun w hw ↦ (hpop_len w hw).trans (Nat.le_succ _),
          fun p hp ↦ let ⟨hu, hne, hp2, _⟩ := hnext_sp p hp; ⟨hu, .inr ⟨hne, hp2⟩⟩,
          fun _ h ↦ by simp at h, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · have hlen_u : u.length = bfs.gen + 1 :=
            (ProbabilityTheory.mem_ulamHarrisGenFinset.mp hu).1
          have hnot_pop : u ∉ popped := fun hup ↦ by
            have := hpop_len u hup; omega
          have hd := dropLast_mem_ulamHarrisGenFinset hu
          have hdp : u.dropLast ∈ popped := (hcov_c u.dropLast hd.1).mpr (by rw [hr.1]; simp)
          have hin : u ∈ bfs.q_next.map Prod.fst := (hcov_n u hu).mpr hdp
          exact ⟨fun h ↦ (hnot_pop h).elim, fun h ↦ (h hin).elim⟩
        · have hd := dropLast_mem_ulamHarrisGenFinset hu
          have hdp : u.dropLast ∉ popped := fun hup ↦ by
            have hlen_d : u.dropLast.length = bfs.gen + 1 :=
              (ProbabilityTheory.mem_ulamHarrisGenFinset.mp hd.1).1
            have := hpop_len u.dropLast hup; omega
          simp [hdp]
      · have hqc_ne : bfs.q_cur ≠ [] := fun h ↦ by
          apply hr ⟨h, ?_⟩
          intro hn
          exact hnot_empty ⟨List.isEmpty_iff.mpr h, List.isEmpty_iff.mpr hn⟩
        exact ⟨hgen_le, hcur_nd, hnext_nd, hqc_ne, hr_old, hpop_len, hcur_sp, hnext_sp,
          hcov_c, hcov_n⟩
    obtain ⟨hr_gle, hr_cnd, hr_nnd, hr_qne, hr_r, hr_plen, hr_csp, hr_nsp, hr_covc, hr_covn⟩ :=
      hroll_inv
    obtain ⟨⟨u, parentPos⟩, rest, hq_eq⟩ := List.ne_nil_iff_exists_cons.mp hr_qne
    have hhw : bfsHeadWord bfs = u := by rw [bfsHeadWord_def, hq_eq]
    have hu_gen : u ∈ ProbabilityTheory.ulamHarrisGenFinset s.1 bfs.rolloverGen.gen :=
      (hr_csp (u, parentPos) (hq_eq ▸ List.mem_cons_self)).1
    have hu_pos : (u = [] ∧ parentPos = 0) ∨
        (u ≠ [] ∧ parentPos = lazyNodePos s u.dropLast) :=
      (hr_csp (u, parentPos) (hq_eq ▸ List.mem_cons_self)).2
    have hchild_eq : (if u = [] then (0 : Fin d → ℤ) else parentPos + s.2 u) = lazyNodePos s u := by
      rcases hu_pos with ⟨rfl, rfl⟩ | ⟨hne, rfl⟩
      · simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
        conv_rhs => rw [← List.dropLast_append_getLast hne]
        rw [lazyNodePos_snoc, List.dropLast_append_getLast hne]
    have hu_not_pop : u ∉ popped := by
      intro hup
      exact (hr_covc u hu_gen).mp hup (by rw [hq_eq]; exact List.mem_map_of_mem List.mem_cons_self)
    have hrest_not_u : u ∉ rest.map Prod.fst := by
      have h1 := hr_cnd; rw [hq_eq, List.map_cons, List.nodup_cons] at h1; exact h1.1
    have hrest_nd : (rest.map Prod.fst).Nodup := by
      have h1 := hr_cnd; rw [hq_eq, List.map_cons, List.nodup_cons] at h1; exact h1.2
    rw [hhw, bfsPopStep_def, hq_eq]; dsimp only
    rw [hr_r, Bool.false_or, hchild_eq]
    let childPos := lazyNodePos s u
    let children := (List.range (s.1 u)).map fun j ↦ (u ++ [j], childPos)
    have hch_map : children.map Prod.fst = (List.range (s.1 u)).map fun j ↦ u ++ [j] := by
      simp [children]
    have hch_nd : (children.map Prod.fst).Nodup := by
      rw [hch_map]
      exact List.nodup_range.map fun a b hab ↦ (List.cons.inj (List.append_cancel_left hab)).1
    have hch_disj : ∀ w ∈ bfs.rolloverGen.q_next.map Prod.fst, w ∉ children.map Prod.fst := by
      intro w hw hwc
      rw [List.mem_map] at hw; rcases hw with ⟨p, hp, rfl⟩
      rw [hch_map, List.mem_map] at hwc; rcases hwc with ⟨j, _, hj⟩
      have hd := (hr_nsp p hp).2.2.2
      rw [← hj, dropLast_snoc_eq] at hd
      exact hu_not_pop hd
    refine
      { gen_le := hr_gle
        popped_sub := Finset.insert_subset_iff.mpr ⟨by
          rw [ProbabilityTheory.mem_ulamHarrisBallFinset]
          have hu_m := ProbabilityTheory.mem_ulamHarrisGenFinset.mp hu_gen
          exact ⟨hu_m.1.symm ▸ hr_gle, hu_m.2⟩, hpop_sub⟩
        popped_len_le := fun w hw ↦ by
          rcases Finset.mem_insert.mp hw with rfl | hwp
          · exact (ProbabilityTheory.mem_ulamHarrisGenFinset.mp hu_gen).1.le
          · exact hr_plen w hwp
        cur_nodup := hrest_nd
        next_nodup := by
          rw [List.map_append]
          exact hr_nnd.append hch_nd fun w hw1 hw2 ↦ hch_disj w hw1 hw2
        cur_spec := fun p hp ↦ hr_csp p (hq_eq ▸ List.mem_cons_of_mem _ hp)
        next_spec := fun p hp ↦ by
          rcases List.mem_append.mp hp with hp1 | hp2
          · obtain ⟨ha, hb, hc, hd⟩ := hr_nsp p hp1
            exact ⟨ha, hb, hc, Finset.mem_insert_of_mem hd⟩
          · simp only [List.mem_map, List.mem_range] at hp2
            rcases hp2 with ⟨j, hj, rfl⟩
            exact ⟨(mem_ulamHarrisGenFinset_snoc_iff hu_gen).mpr hj, by simp,
              by simp, by simp⟩
        not_reached_cov := fun _ ↦ ⟨fun w hw ↦ by
          by_cases hwu : w = u
          · subst hwu; simp [hrest_not_u]
          · rw [Finset.mem_insert, or_iff_right hwu, hr_covc w hw, hq_eq, List.map_cons,
              List.mem_cons, not_or, and_iff_right hwu],
          fun w hw ↦ by
            rw [List.map_append, List.mem_append, Finset.mem_insert, hr_covn w hw, or_comm]
            refine or_congr_left ?_
            simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
            have hd := dropLast_mem_ulamHarrisGenFinset hw
            constructor
            · rintro ⟨j, _, rfl⟩; exact dropLast_snoc_eq u j
            · intro hdw
              refine ⟨w.getLast (List.ne_nil_of_length_eq_add_one
                (ProbabilityTheory.mem_ulamHarrisGenFinset.mp hw).1), hdw ▸ hd.2.2, ?_⟩
              conv_rhs => rw [hd.2.1, hdw]⟩
        not_reached_popped := fun hdec1 hT2 w hw hlen h1s ↦ by
          simp only [decide_eq_false_iff_not, not_and] at hdec1
          rcases Finset.mem_insert.mp hw with rfl | hwp
          · have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hgen_eq : bfs.rolloverGen.gen = T_2 := by
              have := (ProbabilityTheory.mem_ulamHarrisGenFinset.mp hu_gen).1; omega
            exact fun hpos ↦ hdec1 hne hgen_eq hpos h1s
          · refine hpop_nr hr_old hT2 w hwp hlen h1s }

private lemma bfsPoppedSet_card_of_not_done {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ)
    (s : LazyBranchingSample d) {t : ℕ} (hnot : (bfsTraceFromSample T_2 v s t).done T_2 = false) :
    #(bfsPoppedSet T_2 v s t) = t := by
  induction t with
  | zero => simp [bfsPoppedSet]
  | succ t ih =>
    have hprev : (bfsTraceFromSample T_2 v s t).done T_2 = false := by
      by_contra h
      have ht := Bool.eq_true_of_not_eq_false h
      rw [bfsTraceFromSample_succ, bfsStep_of_done _ _ _ ht] at hnot
      simp [ht] at hnot
    have ih' := ih hprev
    dsimp only [bfsPoppedSet]
    rw [ite_eq_right_iff.mpr (by simp [hprev])]
    have inv := bfsSampleInv_step T_2 v s t
    have hr : (bfsTraceFromSample T_2 v s t).reached = false := by
      by_contra h; have := Bool.eq_true_of_not_eq_false h
      have hd : (bfsTraceFromSample T_2 v s t).done T_2 = true := by
        simp [BFSSeqState.done_def, this]
      simp [hd] at hprev
    have hnot_empty : ¬ ((bfsTraceFromSample T_2 v s t).q_cur.isEmpty ∧
        (bfsTraceFromSample T_2 v s t).q_next.isEmpty) := fun h ↦ by
      have := hprev; simp [BFSSeqState.done_def, h.1, h.2] at this
    have hq_ne : (bfsTraceFromSample T_2 v s t).rolloverGen.q_cur ≠ [] := by
      rw [BFSSeqState.rolloverGen_def]
      split_ifs with hr0
      · exact hr0.2
      · intro h0
        apply hr0 ⟨h0, fun hn ↦ hnot_empty ⟨List.isEmpty_iff.mpr h0, List.isEmpty_iff.mpr hn⟩⟩
    obtain ⟨⟨u, parentPos⟩, rest, hq_eq⟩ := List.ne_nil_iff_exists_cons.mp hq_ne
    have hhw : bfsHeadWord (bfsTraceFromSample T_2 v s t) = u := by rw [bfsHeadWord_def, hq_eq]
    have hmem_cur : (u, parentPos) ∈ (bfsTraceFromSample T_2 v s t).rolloverGen.q_cur := by
      rw [hq_eq]; exact List.mem_cons_self
    have hu_not_pop : u ∉ bfsPoppedSet T_2 v s t := by
      rw [BFSSeqState.rolloverGen_def] at hmem_cur hq_eq
      split_ifs at hmem_cur with hr0
      · have hnext := (inv.next_spec _ hmem_cur).1
        intro hup; have hlen := inv.popped_len_le u hup
        have hlen2 := (ProbabilityTheory.mem_ulamHarrisGenFinset.mp hnext).1
        dsimp only at hlen2; omega
      · have hu_gen := (inv.cur_spec _ hmem_cur).1
        intro hup
        exact (inv.not_reached_cov hr).1 u hu_gen |>.mp hup (List.mem_map_of_mem hmem_cur)
    rw [hhw, Finset.card_insert_of_notMem hu_not_pop, ih']

/-- **Deterministic BFS completeness**: if `1 ≤ T_2` and a sample `s : LazyBranchingSample d` has an
alive vertex `u` at generation `T_2` with `lazyNodePos s u = v`, `1 ≤ s.1 u`, and
`ulamHarrisBallSize s.1 T_2 < L_cap`, then `L_cap` steps of `bfsTraceFromSample` reach `v`. -/
theorem bfsTraceFromSample_reached_of_mem {d : ℕ} {T_2 L_cap : ℕ} (hT2 : 1 ≤ T_2)
    (v : Fin d → ℤ) {s : LazyBranchingSample d}
    {u : List ℕ} (hu : u ∈ ProbabilityTheory.ulamHarrisGenFinset s.1 T_2)
    (hpos : lazyNodePos s u = v) (h1s : 1 ≤ s.1 u)
    (hball : ProbabilityTheory.ulamHarrisBallSize s.1 T_2 < L_cap) :
    (bfsTraceFromSample T_2 v s L_cap).reached = true := by
  by_contra hnr
  have hnr_f : (bfsTraceFromSample T_2 v s L_cap).reached = false := Bool.eq_false_iff.mpr hnr
  have inv := bfsSampleInv_step T_2 v s L_cap
  have hdone : (bfsTraceFromSample T_2 v s L_cap).done T_2 = true := by
    by_contra hnd
    have hc := bfsPoppedSet_card_of_not_done T_2 v s (Bool.eq_false_iff.mpr hnd)
    have hle := (Finset.card_le_card inv.popped_sub).trans_eq
      (ProbabilityTheory.ulamHarrisBallSize_apply s.1 T_2).symm
    omega
  rw [BFSSeqState.done_def, hnr_f, Bool.false_or] at hdone
  rcases Bool.or_eq_true_iff.mp hdone with hboth | hend
  · have hqc : (bfsTraceFromSample T_2 v s L_cap).q_cur = [] :=
      List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hboth).1
    have hqn : (bfsTraceFromSample T_2 v s L_cap).q_next = [] :=
      List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hboth).2
    have hgen_lt : (bfsTraceFromSample T_2 v s L_cap).gen < T_2 := by
      rcases lt_or_eq_of_le inv.gen_le with hlt | heq
      · exact hlt
      · have hu_gen : u ∈ ProbabilityTheory.ulamHarrisGenFinset s.1
            (bfsTraceFromSample T_2 v s L_cap).gen := by rw [heq]; exact hu
        have hu_pop := ((inv.not_reached_cov hnr_f).1 u hu_gen).mpr (by simp [hqc])
        exact absurd hpos (inv.not_reached_popped hnr_f hT2 u hu_pop
          (ProbabilityTheory.mem_ulamHarrisGenFinset.mp hu).1 h1s)
    let w := u.take ((bfsTraceFromSample T_2 v s L_cap).gen + 1)
    have hu_mem := ProbabilityTheory.mem_ulamHarrisGenFinset.mp hu
    have hw_alive : ProbabilityTheory.ulamHarrisAlive s.1 w = true :=
      ProbabilityTheory.ulamHarrisAlive_of_prefix (List.take_prefix _ _) hu_mem.2
    have hw_gen : w ∈ ProbabilityTheory.ulamHarrisGenFinset s.1
        ((bfsTraceFromSample T_2 v s L_cap).gen + 1) := by
      rw [ProbabilityTheory.mem_ulamHarrisGenFinset, List.length_take, hu_mem.1]
      exact ⟨min_eq_left hgen_lt, hw_alive⟩
    have hd := dropLast_mem_ulamHarrisGenFinset hw_gen
    have hdp := ((inv.not_reached_cov hnr_f).1 w.dropLast hd.1).mpr (by simp [hqc])
    have hin := ((inv.not_reached_cov hnr_f).2 w hw_gen).mpr hdp
    simp [hqn] at hin
  · have hge : T_2 ≤ (bfsTraceFromSample T_2 v s L_cap).gen :=
      decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hend).1
    have hqc : (bfsTraceFromSample T_2 v s L_cap).q_cur = [] :=
      List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hend).2
    have hgen_eq : (bfsTraceFromSample T_2 v s L_cap).gen = T_2 := le_antisymm inv.gen_le hge
    have hu_gen : u ∈ ProbabilityTheory.ulamHarrisGenFinset s.1
        (bfsTraceFromSample T_2 v s L_cap).gen := by rw [hgen_eq]; exact hu
    have hu_pop := ((inv.not_reached_cov hnr_f).1 u hu_gen).mpr (by simp [hqc])
    exact absurd hpos (inv.not_reached_popped hnr_f hT2 u hu_pop
      (ProbabilityTheory.mem_ulamHarrisGenFinset.mp hu).1 h1s)

end BFSCompleteness

/-! ### 2. Finite Canonical Trajectory Decomposition on `LazyBranchingSample` -/

section CanonicalTrajectoryLaw

/-- Finite step alphabet `(0..B_max) × range (lazyLatticeStep d)`. -/
def stepAlphabet (d B_max : ℕ) : Finset (ℕ × (Fin d → ℤ)) :=
  (Finset.range (B_max + 1)) ×ˢ (Finset.univ.image (ProbabilityTheory.lazyLatticeStep d))

theorem stepAlphabet_def (d B_max : ℕ) :
    stepAlphabet d B_max =
      (Finset.range (B_max + 1)) ×ˢ (Finset.univ.image (ProbabilityTheory.lazyLatticeStep d)) := by
  rfl

theorem mem_stepAlphabet {d B_max : ℕ} {kδ : ℕ × (Fin d → ℤ)} :
    kδ ∈ stepAlphabet d B_max ↔
      kδ.1 ≤ B_max ∧ kδ.2 ∈ Set.range (ProbabilityTheory.lazyLatticeStep d) := by
  simp only [stepAlphabet, Finset.mem_product, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and, Set.mem_range]
  exact and_congr_left fun _ ↦ Nat.lt_succ_iff

/-- Product probability of step outcome `kδ` under `ν × lazyLatticeStepMeasure d`. -/
noncomputable def stepOutcomeProb (d : ℕ) (ν : Measure ℕ) (kδ : ℕ × (Fin d → ℤ)) : ℝ :=
  ν.real {kδ.1} * (ProbabilityTheory.lazyLatticeStepMeasure d).real {kδ.2}

theorem stepOutcomeProb_def (d : ℕ) (ν : Measure ℕ) (kδ : ℕ × (Fin d → ℤ)) :
    stepOutcomeProb d ν kδ =
      ν.real {kδ.1} * (ProbabilityTheory.lazyLatticeStepMeasure d).real {kδ.2} := by rfl

theorem sum_stepAlphabet_stepOutcomeProb (d B_max : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hB : ν (Set.Ioi B_max) = 0) :
    ∑ kδ ∈ stepAlphabet d B_max, stepOutcomeProb d ν kδ = 1 := by
  simp only [stepAlphabet, stepOutcomeProb, Finset.sum_product, ← Finset.mul_sum,
    ← Finset.sum_mul]
  have h1 : ∑ r ∈ Finset.range (B_max + 1), ν.real {r} = 1 := by
    rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _),
      show (⋃ r ∈ Finset.range (B_max + 1), ({r} : Set ℕ)) = (Set.Ioi B_max)ᶜ by
        ext r; simp,
      probReal_compl_eq_one_sub .of_discrete, Measure.real, hB, ENNReal.toReal_zero, sub_zero]
  have h2 : ∑ y ∈ Finset.univ.image (ProbabilityTheory.lazyLatticeStep d),
      (ProbabilityTheory.lazyLatticeStepMeasure d).real {y} = 1 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ ProbabilityTheory.lazyLatticeStep_injective d h)]
    simp only [ProbabilityTheory.lazyLatticeStepMeasure_real_step, Finset.sum_const,
      Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast; have hpos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
    field_simp [hpos.ne']
  rw [h1, h2, mul_one]

/-- Single-step accumulator pairing `BFSSeqState d` with the queried `(word, stepOutcome)` log. -/
def bfsAcc {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) :
    BFSSeqState d × List (List ℕ × ℕ × (Fin d → ℤ)) → ℕ × (Fin d → ℤ) →
      BFSSeqState d × List (List ℕ × ℕ × (Fin d → ℤ))
  | (bfs, log), kδ =>
    if bfs.done T_2 then (bfs, log)
    else (bfsStep T_2 v kδ bfs, log ++ [(bfsHeadWord bfs, kδ)])

theorem bfsAcc_def {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (bfs : BFSSeqState d)
    (log : List (List ℕ × ℕ × (Fin d → ℤ))) (kδ : ℕ × (Fin d → ℤ)) :
    bfsAcc T_2 v (bfs, log) kδ =
      if bfs.done T_2 then (bfs, log)
      else (bfsStep T_2 v kδ bfs, log ++ [(bfsHeadWord bfs, kδ)]) := by rfl

/-- Full accumulator execution on a trace list `h : List (ℕ × (Fin d → ℤ))`. -/
def bfsAccRun {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (h : List (ℕ × (Fin d → ℤ))) :
    BFSSeqState d × List (List ℕ × ℕ × (Fin d → ℤ)) :=
  h.foldl (bfsAcc T_2 v) (BFSSeqState.init d, [])

theorem bfsAccRun_nil {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) :
    bfsAccRun T_2 v [] = (BFSSeqState.init d, []) := by rfl

theorem bfsAccRun_snoc {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (h : List (ℕ × (Fin d → ℤ)))
    (kδ : ℕ × (Fin d → ℤ)) :
    bfsAccRun T_2 v (h ++ [kδ]) = bfsAcc T_2 v (bfsAccRun T_2 v h) kδ := by
  simp [bfsAccRun]

/-- Finite canonical history finset of length `t` over `stepAlphabet d B_max`. -/
noncomputable def bfsHist {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (B_max : ℕ) :
    ℕ → Finset (List (ℕ × (Fin d → ℤ)))
  | 0 => {[]}
  | t + 1 =>
    (bfsHist T_2 v B_max t).biUnion fun h ↦
      if (bfsAccRun T_2 v h).1.done T_2 then {h ++ [(0, 0)]}
      else (stepAlphabet d B_max).image fun kδ ↦ h ++ [kδ]

theorem bfsHist_zero {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (B_max : ℕ) :
    bfsHist T_2 v B_max 0 = {[]} := by rfl

theorem bfsHist_succ {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (B_max t : ℕ) :
    bfsHist T_2 v B_max (t + 1) =
      (bfsHist T_2 v B_max t).biUnion fun h ↦
        if (bfsAccRun T_2 v h).1.done T_2 then {h ++ [(0, 0)]}
        else (stepAlphabet d B_max).image fun kδ ↦ h ++ [kδ] := by rfl

theorem length_of_mem_bfsHist {d : ℕ} {T_2 : ℕ} {v : Fin d → ℤ} {B_max t : ℕ}
    {h : List (ℕ × (Fin d → ℤ))} (hh : h ∈ bfsHist T_2 v B_max t) :
    h.length = t := by
  induction t generalizing h with
  | zero => rw [bfsHist_zero, Finset.mem_singleton] at hh; subst hh; rfl
  | succ t ih =>
    rw [bfsHist_succ, Finset.mem_biUnion] at hh
    rcases hh with ⟨h₀, hh₀, hh⟩
    split_ifs at hh
    · rw [Finset.mem_singleton] at hh; subst hh; simp [ih hh₀]
    · rw [Finset.mem_image] at hh; rcases hh with ⟨kδ, _, rfl⟩; simp [ih hh₀]

/-- Probability weight of a trajectory history `h` under `ν`. -/
noncomputable def bfsHistWeight (d : ℕ) (ν : Measure ℕ) (T_2 : ℕ) (v : Fin d → ℤ)
    (h : List (ℕ × (Fin d → ℤ))) : ℝ :=
  ((bfsAccRun T_2 v h).2.map fun p ↦ stepOutcomeProb d ν p.2).prod

theorem bfsHistWeight_nil (d : ℕ) (ν : Measure ℕ) (T_2 : ℕ) (v : Fin d → ℤ) :
    bfsHistWeight d ν T_2 v [] = 1 := by simp [bfsHistWeight, bfsAccRun_nil]

theorem bfsHistWeight_snoc (d : ℕ) (ν : Measure ℕ) (T_2 : ℕ) (v : Fin d → ℤ)
    (h : List (ℕ × (Fin d → ℤ))) (kδ : ℕ × (Fin d → ℤ)) :
    bfsHistWeight d ν T_2 v (h ++ [kδ]) =
      if (bfsAccRun T_2 v h).1.done T_2 then bfsHistWeight d ν T_2 v h
      else bfsHistWeight d ν T_2 v h * stepOutcomeProb d ν kδ := by
  dsimp only [bfsHistWeight]
  rw [bfsAccRun_snoc]
  rcases hacc : bfsAccRun T_2 v h with ⟨bfs, log⟩
  dsimp only [bfsAcc]
  split_ifs
  · rfl
  · simp

theorem bfsHistWeight_nonneg (d : ℕ) (ν : Measure ℕ) (T_2 : ℕ) (v : Fin d → ℤ)
    (h : List (ℕ × (Fin d → ℤ))) : 0 ≤ bfsHistWeight d ν T_2 v h := by
  dsimp only [bfsHistWeight]
  exact List.prod_nonneg fun x hx ↦ by
    simp only [List.mem_map] at hx; rcases hx with ⟨p, _, rfl⟩
    exact mul_nonneg measureReal_nonneg measureReal_nonneg

theorem sum_bfsHistWeight (d B_max : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hB : ν (Set.Ioi B_max) = 0) (T_2 : ℕ) (v : Fin d → ℤ) (t : ℕ) :
    ∑ h ∈ bfsHist T_2 v B_max t, bfsHistWeight d ν T_2 v h = 1 := by
  induction t with
  | zero => simp [bfsHist_zero, bfsHistWeight_nil]
  | succ t ih =>
    rw [bfsHist_succ, Finset.sum_biUnion]
    · calc ∑ h ∈ bfsHist T_2 v B_max t,
            ∑ h' ∈ (if (bfsAccRun T_2 v h).1.done T_2 then {h ++ [(0, 0)]}
              else (stepAlphabet d B_max).image fun kδ ↦ h ++ [kδ]),
            bfsHistWeight d ν T_2 v h'
          = ∑ h ∈ bfsHist T_2 v B_max t, bfsHistWeight d ν T_2 v h :=
            Finset.sum_congr rfl fun h _ ↦ by
              split_ifs with hdone
              · rw [Finset.sum_singleton, bfsHistWeight_snoc,
                  ite_eq_left_iff.mpr fun hc ↦ absurd hdone hc]
              · rw [Finset.sum_image (fun _ _ _ _ heq ↦
                  (List.cons.inj (List.append_cancel_left heq)).1)]
                simp_rw [bfsHistWeight_snoc, ite_eq_right_iff.mpr fun hc ↦ absurd hc hdone,
                  ← Finset.mul_sum, sum_stepAlphabet_stepOutcomeProb d B_max ν hB, mul_one]
        _ = 1 := ih
    · intro h₁ hh₁ h₂ hh₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro h h1 h2
      dsimp only at h1 h2
      split_ifs at h1 h2
      · rw [Finset.mem_singleton] at h1 h2
        have hlen := length_of_mem_bfsHist hh₁
        have heq := List.append_inj (h1.symm.trans h2)
          (by simp [hlen, length_of_mem_bfsHist hh₂])
        exact hne heq.1
      · rw [Finset.mem_singleton] at h1; rw [Finset.mem_image] at h2
        rcases h2 with ⟨kδ, _, hk2⟩
        have hlen := length_of_mem_bfsHist hh₁
        have heq := List.append_inj (h1.symm.trans hk2.symm)
          (by simp [hlen, length_of_mem_bfsHist hh₂])
        exact hne heq.1
      · rw [Finset.mem_image] at h1; rw [Finset.mem_singleton] at h2
        rcases h1 with ⟨kδ, _, hk1⟩
        have hlen := length_of_mem_bfsHist hh₁
        have heq := List.append_inj (hk1.trans h2)
          (by simp [hlen, length_of_mem_bfsHist hh₂])
        exact hne heq.1
      · rw [Finset.mem_image] at h1 h2
        rcases h1 with ⟨k₁, _, hk1⟩; rcases h2 with ⟨k₂, _, hk2⟩
        have hlen := length_of_mem_bfsHist hh₁
        have heq := List.append_inj (hk1.trans hk2.symm)
          (by simp [hlen, length_of_mem_bfsHist hh₂])
        exact hne heq.1

private lemma bfsAccRun_log_nodup {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ)
    (h : List (ℕ × (Fin d → ℤ))) :
    ((bfsAccRun T_2 v h).2.map Prod.fst).Nodup := by
  have hinv :
      let (bfs, log) := bfsAccRun T_2 v h
      let words := log.map Prod.fst
      words.Nodup ∧ (bfs.q_cur.map Prod.fst).Nodup ∧ (bfs.q_next.map Prod.fst).Nodup ∧
        (∀ p ∈ bfs.q_cur, p.1.length = bfs.gen ∧ p.1 ∉ words) ∧
        (∀ p ∈ bfs.q_next, p.1.length = bfs.gen + 1 ∧ p.1 ∉ words ∧
          p.1 ≠ [] ∧ p.1.dropLast ∈ words) ∧
        (∀ w ∈ words, w.length ≤ bfs.gen) := by
    induction h using List.reverseRecOn with
    | nil =>
      rw [bfsAccRun_nil, BFSSeqState.init_def]
      refine ⟨List.nodup_nil, by simp, by simp,
        fun p hp ↦ ?_, fun p hp ↦ by simp at hp, fun _ hp ↦ by simp at hp⟩
      simp only [List.mem_singleton] at hp; subst hp; simp
    | append_singleton h₀ kδ ih =>
      rw [bfsAccRun_snoc]
      rcases hacc : bfsAccRun T_2 v h₀ with ⟨bfs, log⟩
      rw [hacc] at ih
      dsimp only at ih
      dsimp only [bfsAcc]
      by_cases hdone : bfs.done T_2
      · rw [ite_eq_left_iff.mpr (by simp [hdone])]; exact ih
      have hdone_f : bfs.done T_2 = false := Bool.eq_false_iff.mpr hdone
      rw [ite_eq_right_iff.mpr (by simp [hdone_f])]
      obtain ⟨hwnd, hcnd, hnnd, hc_sp, hn_sp, hw_len⟩ := ih
      have hnot_empty : ¬ (bfs.q_cur.isEmpty ∧ bfs.q_next.isEmpty) := fun h ↦ by
        have := hdone_f; simp [BFSSeqState.done_def, h.1, h.2] at this
      have hroll : (bfs.rolloverGen.q_cur.map Prod.fst).Nodup ∧
          (bfs.rolloverGen.q_next.map Prod.fst).Nodup ∧ bfs.rolloverGen.q_cur ≠ [] ∧
          (∀ p ∈ bfs.rolloverGen.q_cur, p.1.length = bfs.rolloverGen.gen ∧ p.1 ∉ log.map Prod.fst) ∧
          (∀ p ∈ bfs.rolloverGen.q_next, p.1.length = bfs.rolloverGen.gen + 1 ∧
            p.1 ∉ log.map Prod.fst ∧ p.1 ≠ [] ∧ p.1.dropLast ∈ log.map Prod.fst) ∧
          (∀ w ∈ log.map Prod.fst, w.length ≤ bfs.rolloverGen.gen) := by
        rw [BFSSeqState.rolloverGen_def]
        split_ifs with hr
        · exact ⟨hnnd, by simp, hr.2,
            fun p hp ↦ let ⟨ha, hb, _, _⟩ := hn_sp p hp; ⟨ha, hb⟩,
            fun _ hp ↦ by simp at hp, fun w hw ↦ (hw_len w hw).trans (Nat.le_succ _)⟩
        · have hne : bfs.q_cur ≠ [] := fun hc ↦
            hr ⟨hc, fun hn ↦ hnot_empty ⟨List.isEmpty_iff.mpr hc, List.isEmpty_iff.mpr hn⟩⟩
          exact ⟨hcnd, hnnd, hne, hc_sp, hn_sp, hw_len⟩
      obtain ⟨r_cnd, r_nnd, r_qne, r_csp, r_nsp, r_wlen⟩ := hroll
      obtain ⟨⟨u, parentPos⟩, rest, hq_eq⟩ := List.ne_nil_iff_exists_cons.mp r_qne
      have hhw : bfsHeadWord bfs = u := by rw [bfsHeadWord_def, hq_eq]
      have hu_sp := r_csp (u, parentPos) (hq_eq ▸ List.mem_cons_self)
      have hrest_not_u : u ∉ rest.map Prod.fst := by
        have h1 := r_cnd; rw [hq_eq, List.map_cons, List.nodup_cons] at h1; exact h1.1
      have hrest_nd : (rest.map Prod.fst).Nodup := by
        have h1 := r_cnd; rw [hq_eq, List.map_cons, List.nodup_cons] at h1; exact h1.2
      rw [hhw, bfsStep_def, ite_eq_right_iff.mpr (by simp [hdone_f]), bfsPopStep_def, hq_eq]
      dsimp only
      let childPos := if u = [] then (0 : Fin d → ℤ) else parentPos + kδ.2
      let children := (List.range kδ.1).map fun j ↦ (u ++ [j], childPos)
      have hch_map : children.map Prod.fst = (List.range kδ.1).map fun j ↦ u ++ [j] := by
        simp [children]
      have hch_nd : (children.map Prod.fst).Nodup := by
        rw [hch_map]
        exact List.nodup_range.map fun a b hab ↦ (List.cons.inj (List.append_cancel_left hab)).1
      have hch_disj : ∀ w ∈ bfs.rolloverGen.q_next.map Prod.fst, w ∉ children.map Prod.fst := by
        intro w hw hwc
        rw [List.mem_map] at hw; rcases hw with ⟨p, hp, rfl⟩
        rw [hch_map, List.mem_map] at hwc; rcases hwc with ⟨j, _, hj⟩
        have hd := (r_nsp p hp).2.2.2
        rw [← hj, dropLast_snoc_eq] at hd
        exact hu_sp.2 hd
      refine ⟨?_, hrest_nd, ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun w hw ↦ ?_⟩
      · rw [List.map_append, List.map_cons, List.map_nil]
        exact hwnd.append (List.nodup_singleton _) fun a ha hb ↦ by
          rw [List.mem_singleton] at hb; subst hb; exact hu_sp.2 ha
      · rw [List.map_append]
        exact r_nnd.append hch_nd fun a ha hb ↦ hch_disj a ha hb
      · have hp' := r_csp p (hq_eq ▸ List.mem_cons_of_mem _ hp)
        rw [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
        refine ⟨hp'.1, ?_⟩
        rintro (h1 | h2)
        · exact hp'.2 h1
        · dsimp only at h2
          exact hrest_not_u (h2 ▸ List.mem_map_of_mem hp)
      · rw [List.map_append, List.map_cons, List.map_nil]
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨ha, hb, hc, hd⟩ := r_nsp p hp1
          refine ⟨ha, ?_, hc, List.mem_append_left _ hd⟩
          rw [List.mem_append, List.mem_singleton]
          rintro (h1 | h2)
          · exact hb h1
          · rw [h2, hu_sp.1] at ha; omega
        · simp only [List.mem_map, List.mem_range] at hp2
          rcases hp2 with ⟨j, _, rfl⟩
          refine ⟨by simp [hu_sp.1], ?_, by simp, by simp⟩
          rw [List.mem_append, List.mem_singleton]
          rintro (h1 | h2)
          · have hl := r_wlen _ h1; simp only [List.length_append, List.length_singleton] at hl
            have hulen := hu_sp.1; dsimp only at hulen; omega
          · have h2' := congrArg List.length h2; simp at h2'
      · rw [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hw
        rcases hw with h1 | h2
        · exact r_wlen w h1
        · rw [h2]; exact hu_sp.1.le
  rcases hacc : bfsAccRun T_2 v h with ⟨bfs, log⟩
  rw [hacc] at hinv; exact hinv.1

/-- Cylinder event on `LazyBranchingSample d` fixing all active coordinates queried along `h`. -/
def bfsSampleCyl {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (h : List (ℕ × (Fin d → ℤ))) :
    Set (LazyBranchingSample d) :=
  {s | ∀ x ∈ (bfsAccRun T_2 v h).2, (s.1 x.1, s.2 x.1) = x.2}

theorem bfsSampleCyl_snoc {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (h : List (ℕ × (Fin d → ℤ)))
    (kδ : ℕ × (Fin d → ℤ)) :
    bfsSampleCyl T_2 v (h ++ [kδ]) =
      if (bfsAccRun T_2 v h).1.done T_2 then bfsSampleCyl T_2 v h
      else bfsSampleCyl T_2 v h ∩
        {s | (s.1 (bfsHeadWord (bfsAccRun T_2 v h).1),
          s.2 (bfsHeadWord (bfsAccRun T_2 v h).1)) = kδ} := by
  dsimp only [bfsSampleCyl]
  rw [bfsAccRun_snoc]
  rcases hacc : bfsAccRun T_2 v h with ⟨bfs, log⟩
  dsimp only [bfsAcc]
  split_ifs
  · rfl
  · ext s
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, List.mem_append, List.mem_singleton]
    constructor
    · intro hs
      exact ⟨fun x hx ↦ hs x (.inl hx), hs _ (.inr rfl)⟩
    · rintro ⟨h1, h2⟩ x (hx | rfl)
      · exact h1 x hx
      · exact h2

theorem measurableSet_bfsSampleCyl {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ)
    (h : List (ℕ × (Fin d → ℤ))) :
    MeasurableSet (bfsSampleCyl T_2 v h) := by
  rw [show bfsSampleCyl T_2 v h = ⋂ x ∈ (bfsAccRun T_2 v h).2.toFinset,
      {s : LazyBranchingSample d | s.1 x.1 = x.2.1} ∩
        {s : LazyBranchingSample d | s.2 x.1 = x.2.2} by
    ext s; simp [bfsSampleCyl, Prod.ext_iff]]
  refine MeasurableSet.biInter ((bfsAccRun T_2 v h).2.toFinset.countable_toSet) fun x _ ↦ ?_
  exact (((measurable_pi_apply x.1).comp measurable_fst) (measurableSet_singleton _)).inter
    (((measurable_pi_apply x.1).comp measurable_snd) (measurableSet_singleton _))

theorem bfsTraceFromSample_eq_of_mem_bfsSampleCyl {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ)
    {B_max t : ℕ} {h : List (ℕ × (Fin d → ℤ))} (hh : h ∈ bfsHist T_2 v B_max t)
    {s : LazyBranchingSample d} (hs : s ∈ bfsSampleCyl T_2 v h) :
    bfsTraceFromSample T_2 v s t = (bfsAccRun T_2 v h).1 := by
  induction t generalizing h with
  | zero =>
    rw [bfsHist_zero, Finset.mem_singleton] at hh; subst hh
    simp [bfsAccRun_nil]
  | succ t ih =>
    rw [bfsHist_succ, Finset.mem_biUnion] at hh
    rcases hh with ⟨h₀, hh₀, hh⟩
    have hs_sub : s ∈ bfsSampleCyl T_2 v h₀ := by
      split_ifs at hh with hd
      · rw [Finset.mem_singleton] at hh; subst hh
        rw [bfsSampleCyl_snoc, ite_eq_left_iff.mpr fun h ↦ absurd hd h] at hs; exact hs
      · rw [Finset.mem_image] at hh; rcases hh with ⟨kδ, _, rfl⟩
        rw [bfsSampleCyl_snoc, ite_eq_right_iff.mpr fun h ↦ absurd h hd] at hs; exact hs.1
    have ih₀ := ih hh₀ hs_sub
    split_ifs at hh with hdone
    · rw [Finset.mem_singleton] at hh; subst hh
      rw [bfsAccRun_snoc]
      rcases hacc : bfsAccRun T_2 v h₀ with ⟨bfs, log⟩
      rw [hacc] at hdone ih₀
      dsimp only [bfsAcc]; rw [ite_eq_left_iff.mpr (by simp [hdone]), bfsTraceFromSample_succ, ih₀]
      exact bfsStep_of_done T_2 v _ hdone
    · rw [Finset.mem_image] at hh; rcases hh with ⟨kδ, _, rfl⟩
      rw [bfsSampleCyl_snoc] at hs
      rw [ite_eq_right_iff.mpr (by simp [hdone])] at hs
      rw [bfsAccRun_snoc]
      rcases hacc : bfsAccRun T_2 v h₀ with ⟨bfs, log⟩
      rw [hacc] at hdone ih₀ hs
      dsimp only [bfsAcc]; rw [ite_eq_right_iff.mpr (by simp [hdone])]
      rw [bfsTraceFromSample_succ, ih₀]
      have hpair := hs.2; dsimp only at hpair ⊢
      rw [hpair]

private def lookupLog {α : Type*} [Inhabited α] (log : List (List ℕ × α)) (u : List ℕ) : α :=
  match log with
  | [] => default
  | (w, a) :: rest => if w = u then a else lookupLog rest u

private lemma lookupLog_eq_of_mem {α : Type*} [Inhabited α] {log : List (List ℕ × α)}
    (hnd : (log.map Prod.fst).Nodup) {u : List ℕ} {a : α} (hu : (u, a) ∈ log) :
    lookupLog log u = a := by
  induction log with
  | nil => simp at hu
  | cons hd tl ih =>
    rcases hd with ⟨w, b⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hu with h1 | h2
    · cases h1; simp [lookupLog]
    · have hne : w ≠ u := fun e ↦ hnd.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) h2)
      simp only [lookupLog, hne, ↓reduceIte]; exact ih hnd.2 h2

private lemma list_prod_map_toFinset {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ (l : List α), l.Nodup → (l.map f).prod = ∏ x ∈ l.toFinset, f x
  | [], _ => by simp
  | a :: tl, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (List.mem_toFinset.not.mpr hnd.1), list_prod_map_toFinset f tl hnd.2]

theorem lazyBranchingMeasure_real_bfsSampleCyl {d : ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (T_2 : ℕ) (v : Fin d → ℤ) (h : List (ℕ × (Fin d → ℤ))) :
    (lazyBranchingMeasure d ν).real (bfsSampleCyl T_2 v h) = bfsHistWeight d ν T_2 v h := by
  let log := (bfsAccRun T_2 v h).2
  have hnd : (log.map Prod.fst).Nodup := bfsAccRun_log_nodup T_2 v h
  let S : Finset (List ℕ) := (log.map Prod.fst).toFinset
  have hcyl_eq : bfsSampleCyl T_2 v h =
      (Set.pi (S : Set (List ℕ)) fun u ↦ {(lookupLog log u).1}) ×ˢ
        (Set.pi (S : Set (List ℕ)) fun u ↦ {(lookupLog log u).2}) := by
    ext s
    simp only [bfsSampleCyl, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Finset.mem_coe,
      S, List.mem_toFinset, List.mem_map, Set.mem_singleton_iff]
    constructor
    · intro hs
      refine ⟨fun u ⟨x, hx, hxu⟩ ↦ ?_, fun u ⟨x, hx, hxu⟩ ↦ ?_⟩
      · subst hxu
        rw [lookupLog_eq_of_mem hnd (Prod.eta x ▸ hx)]
        exact (Prod.ext_iff.mp (hs x hx)).1
      · subst hxu
        rw [lookupLog_eq_of_mem hnd (Prod.eta x ▸ hx)]
        exact (Prod.ext_iff.mp (hs x hx)).2
    · rintro ⟨h1, h2⟩ x hx
      have h1' := h1 x.1 ⟨x, hx, rfl⟩
      have h2' := h2 x.1 ⟨x, hx, rfl⟩
      rw [lookupLog_eq_of_mem hnd (Prod.eta x ▸ hx)] at h1' h2'
      exact Prod.ext h1' h2'
  rw [hcyl_eq, Measure.real, lazyBranchingMeasure_def, Measure.prod_prod,
    ProbabilityTheory.gwTreeMeasure_def,
    Measure.infinitePi_pi (fun _ ↦ ν) (fun _ _ ↦ measurableSet_singleton _),
    Measure.infinitePi_pi (fun _ ↦ ProbabilityTheory.lazyLatticeStepMeasure d)
      (fun _ _ ↦ measurableSet_singleton _),
    ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  have hprod_eq : ∏ u ∈ S, ((ν {(lookupLog log u).1}).toReal *
        (ProbabilityTheory.lazyLatticeStepMeasure d {(lookupLog log u).2}).toReal) =
      ∏ x ∈ log.toFinset, stepOutcomeProb d ν x.2 := by
    have hinj : ∀ x ∈ log.toFinset, ∀ y ∈ log.toFinset, x.1 = y.1 → x = y := fun x hx y hy heq ↦ by
      rcases x with ⟨wx, ax⟩; rcases y with ⟨wy, ay⟩
      dsimp only at heq; subst heq
      have hx' := List.mem_toFinset.mp hx; have hy' := List.mem_toFinset.mp hy
      exact Prod.ext rfl ((lookupLog_eq_of_mem hnd hx').symm.trans (lookupLog_eq_of_mem hnd hy'))
    rw [show S = log.toFinset.image Prod.fst by ext u; simp [S],
      Finset.prod_image (fun x hx y hy h ↦ hinj x hx y hy h)]
    exact Finset.prod_congr rfl fun x hx ↦ by
      rw [lookupLog_eq_of_mem hnd (Prod.eta x ▸ List.mem_toFinset.mp hx)]
      rfl
  rw [hprod_eq]
  have hlog_nd : log.Nodup := hnd.of_map Prod.fst
  rw [bfsHistWeight, show (bfsAccRun T_2 v h).2 = log from rfl,
    list_prod_map_toFinset (fun p ↦ stepOutcomeProb d ν p.2) log hlog_nd]

private lemma bfsSampleCyl_pairwiseDisjoint {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ)
    (B_max t : ℕ) :
    (↑(bfsHist T_2 v B_max t) : Set (List (ℕ × (Fin d → ℤ)))).PairwiseDisjoint
      (bfsSampleCyl T_2 v) := by
  induction t with
  | zero => simp [bfsHist_zero]
  | succ t ih =>
    intro h₁ hh₁ h₂ hh₂ hne
    rw [Finset.mem_coe, bfsHist_succ, Finset.mem_biUnion] at hh₁ hh₂
    rcases hh₁ with ⟨h₁', hh₁', ha1⟩; rcases hh₂ with ⟨h₂', hh₂', ha2⟩
    by_cases heq' : h₁' = h₂'
    · subst heq'
      by_cases hdone : (bfsAccRun T_2 v h₁').1.done T_2
      · rw [ite_eq_left_iff.mpr (by simp [hdone]), Finset.mem_singleton] at ha1 ha2
        exact absurd (ha1.trans ha2.symm) hne
      · rw [ite_eq_right_iff.mpr (by simp [hdone]), Finset.mem_image] at ha1 ha2
        rcases ha1 with ⟨k₁, _, rfl⟩; rcases ha2 with ⟨k₂, _, rfl⟩
        have hk : k₁ ≠ k₂ := fun e ↦ hne (e ▸ rfl)
        change Disjoint (bfsSampleCyl T_2 v (h₁' ++ [k₁])) (bfsSampleCyl T_2 v (h₁' ++ [k₂]))
        rw [bfsSampleCyl_snoc, bfsSampleCyl_snoc, ite_eq_right_iff.mpr (by simp [hdone]),
          ite_eq_right_iff.mpr (by simp [hdone])]
        exact Set.disjoint_left.mpr fun s hs1 hs2 ↦ hk (hs1.2.symm.trans hs2.2)
    · have hsub1 : bfsSampleCyl T_2 v h₁ ⊆ bfsSampleCyl T_2 v h₁' := by
        split_ifs at ha1 with hd1
        · rw [Finset.mem_singleton] at ha1; subst ha1
          rw [bfsSampleCyl_snoc, ite_eq_left_iff.mpr fun h ↦ absurd hd1 h]
        · rw [Finset.mem_image] at ha1; rcases ha1 with ⟨kδ, _, rfl⟩
          rw [bfsSampleCyl_snoc, ite_eq_right_iff.mpr fun h ↦ absurd h hd1]
          exact Set.inter_subset_left
      have hsub2 : bfsSampleCyl T_2 v h₂ ⊆ bfsSampleCyl T_2 v h₂' := by
        split_ifs at ha2 with hd2
        · rw [Finset.mem_singleton] at ha2; subst ha2
          rw [bfsSampleCyl_snoc, ite_eq_left_iff.mpr fun h ↦ absurd hd2 h]
        · rw [Finset.mem_image] at ha2; rcases ha2 with ⟨kδ, _, rfl⟩
          rw [bfsSampleCyl_snoc, ite_eq_right_iff.mpr fun h ↦ absurd h hd2]
          exact Set.inter_subset_left
      exact (ih hh₁' hh₂' heq').mono hsub1 hsub2

theorem lazyBranchingMeasure_real_bfsTraceFromSample_reached {d : ℕ} (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {B_max : ℕ} (hB : ν (Set.Ioi B_max) = 0)
    (T_2 : ℕ) (v : Fin d → ℤ) (t : ℕ) :
    (lazyBranchingMeasure d ν).real {s | (bfsTraceFromSample T_2 v s t).reached = true} =
      ∑ h ∈ (bfsHist T_2 v B_max t).filter (fun h ↦ (bfsAccRun T_2 v h).1.reached = true),
        bfsHistWeight d ν T_2 v h := by
  let P := lazyBranchingMeasure d ν
  let Good : Set (LazyBranchingSample d) :=
    {s | ∀ w : List ℕ, s.1 w ≤ B_max ∧ s.2 w ∈ Set.range (ProbabilityTheory.lazyLatticeStep d)}
  have hGood_compl : P Goodᶜ = 0 := by
    have hsub : Goodᶜ ⊆ (⋃ w : List ℕ, {s : LazyBranchingSample d | B_max < s.1 w}) ∪
        (⋃ w : List ℕ,
          {s : LazyBranchingSample d |
            s.2 w ∉ Set.range (ProbabilityTheory.lazyLatticeStep d)}) := by
      intro s hs; simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and] at hs
      rcases hs with ⟨w, hw⟩
      by_cases h1 : s.1 w ≤ B_max
      · exact .inr (Set.mem_iUnion.mpr ⟨w, hw h1⟩)
      · exact .inl (Set.mem_iUnion.mpr ⟨w, Nat.lt_of_not_le h1⟩)
    refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun w ↦ ?_)
      (measure_iUnion_null fun w ↦ ?_))
    · dsimp only [P]
      rw [lazyBranchingMeasure_def, show {s : LazyBranchingSample d | B_max < s.1 w} =
          {ω : List ℕ → ℕ | B_max < ω w} ×ˢ Set.univ by ext s; simp,
        Measure.prod_prod, measure_univ, mul_one]
      change (ProbabilityTheory.gwTreeMeasure ν) ((fun ω : List ℕ → ℕ ↦ ω w) ⁻¹' Set.Ioi B_max) = 0
      rw [← Measure.map_apply (measurable_pi_apply w) measurableSet_Ioi,
        ProbabilityTheory.gwTreeMeasure_map_eval]
      exact hB
    · have h_compl0 : (ProbabilityTheory.lazyLatticeStepMeasure d)
          (Set.range (ProbabilityTheory.lazyLatticeStep d))ᶜ = 0 := by
        have h1 : (ProbabilityTheory.lazyLatticeStepMeasure d).real
            (Set.range (ProbabilityTheory.lazyLatticeStep d)) = 1 := by
          rw [show Set.range (ProbabilityTheory.lazyLatticeStep d) =
              ⋃ y ∈ Finset.univ.image (ProbabilityTheory.lazyLatticeStep d), ({y} : Set _) by
            ext y; simp,
            measureReal_biUnion_finset (fun a _ b _ h ↦ Set.disjoint_singleton.mpr h)
              (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _),
            Finset.sum_image (fun a _ b _ h ↦ ProbabilityTheory.lazyLatticeStep_injective d h)]
          simp only [ProbabilityTheory.lazyLatticeStepMeasure_real_step, Finset.sum_const,
            Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul]
          push_cast; have hpos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
          field_simp [hpos.ne']
        rw [← measureReal_eq_zero_iff (measure_ne_top _ _),
          probReal_compl_eq_one_sub .of_discrete, h1, sub_self]
      dsimp only [P]
      rw [lazyBranchingMeasure_def, show {s : LazyBranchingSample d | s.2 w ∉ Set.range
          (ProbabilityTheory.lazyLatticeStep d)} =
          Set.univ ×ˢ {η : List ℕ → Fin d → ℤ |
            η w ∉ Set.range (ProbabilityTheory.lazyLatticeStep d)}
          by ext s; simp, Measure.prod_prod, measure_univ, one_mul]
      change (Measure.infinitePi fun _ : List ℕ ↦ ProbabilityTheory.lazyLatticeStepMeasure d)
          ((fun η : List ℕ → Fin d → ℤ ↦ η w) ⁻¹'
            (Set.range (ProbabilityTheory.lazyLatticeStep d))ᶜ)
          = 0
      rw [← Measure.map_apply (measurable_pi_apply w)
          (MeasurableSet.of_discrete :
            MeasurableSet (Set.range (ProbabilityTheory.lazyLatticeStep d))ᶜ),
        Measure.infinitePi_map_eval]
      exact h_compl0
  let S_rch := (bfsHist T_2 v B_max t).filter fun h ↦ (bfsAccRun T_2 v h).1.reached = true
  have hcov_good : ∀ s ∈ Good, ∃ h ∈ bfsHist T_2 v B_max t, s ∈ bfsSampleCyl T_2 v h := by
    intro s hs
    induction t with
    | zero => exact ⟨[], by simp [bfsHist_zero], fun x hx ↦ by simp [bfsAccRun_nil] at hx⟩
    | succ t ih =>
      obtain ⟨h₀, hh₀, hs₀⟩ := ih
      by_cases hdone : (bfsAccRun T_2 v h₀).1.done T_2
      · refine ⟨h₀ ++ [(0, 0)], ?_, ?_⟩
        · rw [bfsHist_succ, Finset.mem_biUnion]
          exact ⟨h₀, hh₀, by rw [ite_eq_left_iff.mpr (by simp [hdone]), Finset.mem_singleton]⟩
        · rw [bfsSampleCyl_snoc, ite_eq_left_iff.mpr (by simp [hdone])]; exact hs₀
      · let u := bfsHeadWord (bfsAccRun T_2 v h₀).1
        refine ⟨h₀ ++ [(s.1 u, s.2 u)], ?_, ?_⟩
        · rw [bfsHist_succ, Finset.mem_biUnion]
          exact ⟨h₀, hh₀, by
            rw [ite_eq_right_iff.mpr (by simp [hdone]), Finset.mem_image]
            exact ⟨(s.1 u, s.2 u), mem_stepAlphabet.mpr (hs u), rfl⟩⟩
        · rw [bfsSampleCyl_snoc, ite_eq_right_iff.mpr (by simp [hdone])]; exact ⟨hs₀, rfl⟩
  have hsub1 : (⋃ h ∈ S_rch, bfsSampleCyl T_2 v h) ⊆
      {s | (bfsTraceFromSample T_2 v s t).reached = true} := by
    intro s hs
    rw [Set.mem_iUnion₂] at hs; rcases hs with ⟨h, hh, hsc⟩
    rw [Finset.mem_filter] at hh
    rw [Set.mem_ofPred_eq, bfsTraceFromSample_eq_of_mem_bfsSampleCyl T_2 v hh.1 hsc, hh.2]
  have hsub2 : {s | (bfsTraceFromSample T_2 v s t).reached = true} ∩ Good ⊆
      ⋃ h ∈ S_rch, bfsSampleCyl T_2 v h := by
    intro s ⟨hsr, hsg⟩
    obtain ⟨h, hh, hsc⟩ := hcov_good s hsg
    rw [Set.mem_iUnion₂]
    refine ⟨h, Finset.mem_filter.mpr ⟨hh, ?_⟩, hsc⟩
    rw [← bfsTraceFromSample_eq_of_mem_bfsSampleCyl T_2 v hh hsc]
    exact hsr
  have hmeas_eq : P.real {s | (bfsTraceFromSample T_2 v s t).reached = true} =
      P.real (⋃ h ∈ S_rch, bfsSampleCyl T_2 v h) := by
    refine le_antisymm ?_ (measureReal_mono hsub1 (measure_ne_top _ _))
    calc P.real {s | (bfsTraceFromSample T_2 v s t).reached = true}
        ≤ P.real ({s | (bfsTraceFromSample T_2 v s t).reached = true} ∩ Good ∪ Goodᶜ) :=
          measureReal_mono (fun s hs ↦ by
            by_cases h : s ∈ Good <;> [exact .inl ⟨hs, h⟩; exact .inr h])
            (measure_ne_top _ _)
      _ ≤ P.real ({s | (bfsTraceFromSample T_2 v s t).reached = true} ∩ Good) + P.real Goodᶜ :=
          measureReal_union_le _ _
      _ = P.real ({s | (bfsTraceFromSample T_2 v s t).reached = true} ∩ Good) := by
          simp [Measure.real, hGood_compl]
      _ ≤ P.real (⋃ h ∈ S_rch, bfsSampleCyl T_2 v h) :=
          measureReal_mono hsub2 (measure_ne_top _ _)
  dsimp only [P] at hmeas_eq
  rw [hmeas_eq, measureReal_biUnion_finset (s := S_rch)
      ((bfsSampleCyl_pairwiseDisjoint T_2 v B_max t).subset
        (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      (fun h _ ↦ measurableSet_bfsSampleCyl T_2 v h) (fun _ _ ↦ measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun h _ ↦ lazyBranchingMeasure_real_bfsSampleCyl ν T_2 v h

/-- **Combined critical-thinned BFS trajectory lower bound**: for any bounded supercritical law
`ν_sub`, `τ > 0`, and `C_dist > 0`, eventually in `m`, for any `‖v‖₁ ≤ √T_2`, the total weight of
reached canonical BFS trajectories of length `L_cap` is at least `c_hit / (log m)^(d + 2)`. -/
theorem sum_bfsHistWeight_reached_ge {d : ℕ} (hd : 1 ≤ d) (ν_sub : Measure ℕ)
    [IsProbabilityMeasure ν_sub] {B_max : ℕ} (hB : ν_sub (Set.Ioi B_max) = 0)
    (hsup : 1 < offspringMean ν_sub) {τ C_dist : ℝ} (hτ : 0 < τ) (hC : 0 < C_dist) :
    ∃ c_hit > 0, ∀ᶠ m : ℕ in atTop,
      let T_2 := max 1 (Nat.ceil ((C_dist * Real.log (m : ℝ)) ^ 2))
      let L_cap := max 1 (Nat.ceil ((m : ℝ) ^ (τ / 4)))
      ∀ v : Fin d → ℤ, ((∑ j : Fin d, (v j).natAbs : ℕ) : ℝ) ≤ Real.sqrt (T_2 : ℝ) →
        c_hit / (Real.log (m : ℝ)) ^ (d + 2) ≤
          ∑ h ∈ (bfsHist T_2 v B_max L_cap).filter (fun h ↦ (bfsAccRun T_2 v h).1.reached = true),
            bfsHistWeight d (criticalThinnedLaw ν_sub) T_2 v h := by
  obtain ⟨c_hit, hchit, hev⟩ := critical_thinned_subtree_window_lower hd ν_sub hB hsup hτ hC
  refine ⟨c_hit, hchit, ?_⟩
  filter_upwards [hev] with m hm; intro T_2 L_cap v hv
  let ν_crit := criticalThinnedLaw ν_sub
  have _ : IsProbabilityMeasure ν_crit := isProbabilityMeasure_criticalThinnedLaw ν_sub hsup.le
  rw [← lazyBranchingMeasure_real_bfsTraceFromSample_reached ν_crit
    (criticalThinnedLaw_Ioi_eq_zero ν_sub hB) T_2 v L_cap]
  refine (hm v hv).trans (measureReal_mono (fun s ⟨⟨u, hu, hpos, h1s⟩, hball⟩ ↦ ?_)
    (measure_ne_top _ _))
  exact bfsTraceFromSample_reached_of_mem (le_max_left 1 _) v hu hpos h1s hball

end CanonicalTrajectoryLaw

end Papers.arxiv_2108_04112
