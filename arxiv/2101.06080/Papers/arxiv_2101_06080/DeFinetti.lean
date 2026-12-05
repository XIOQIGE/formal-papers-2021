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
public import Papers.arxiv_2101_06080.TailPartitions

/-!
# The de Finetti Merging Lemma (Lemma 4)

Formalization of Lemma 4 (Section 4.2, lines 281–311) of A. M. Vershik and
N. V. Tsilevich, *Ergodicity and totality of partitions associated with the RSK correspondence*
(`arXiv:2101.06080`), proved entirely under standard Lean axioms via a 3-state first-row coupling
(`eq`, `plusOne`, `swapOne`), bubble-sort reduction to descending initial segments, and induction
over rows via `infBumpSeq`.

## Main declarations

* `Papers.«arxiv-2101.06080».lemma_definetti_on_flushingSet`:
  Deterministic Lemma 4 on `flushingSet k`: if `x, y ∈ flushingSet k` and
  `deFinettiRel n x y`, then `∃ N ≥ n, youngTailRel N x y`.
* `Papers.«arxiv-2101.06080».finPermAction`,
  `Papers.«arxiv-2101.06080».permClosedFlushingSet`,
  `Papers.«arxiv-2101.06080».measurableSet_permClosedFlushingSet`,
  `Papers.«arxiv-2101.06080».bernoulliMeasure_permClosedFlushingSet_compl`,
  `Papers.«arxiv-2101.06080».lemma_definetti_on_permClosedFlushingSet`:
  Finite-permutation-invariant conull flushing set and one-sided deterministic merging.
* `Papers.«arxiv-2101.06080».ae_lemma_definetti`:
  Almost-sure Lemma 4 under `bernoulliMeasure p`.

## Source correspondence

* Section 4.2 (Lemma 4, lines 281–311): `lemma_definetti_on_flushingSet`,
  `lemma_definetti_on_permClosedFlushingSet`, `ae_lemma_definetti`.

## Formalization notes

None in the statement; the first-row adjacent-transposition coupling accounts for both the
`plusOne` and `swapOne` post-transposition configurations.
-/

public section

namespace Papers.arxiv_2101_06080

open MeasureTheory

/-! ### Sorted-list splitting and 3-state first-row coupling -/

private lemma getD_zero_eq_headD' {α : Type*} (L : List (List α)) :
    L.getD 0 [] = L.headD [] := by
  cases L <;> rfl

private lemma getD_zero_rskP_sortedLE' {α : Type*} [LinearOrder α] (w : List α) :
    ((rskP w).getD 0 []).SortedLE := by
  have htab := isTableauRows_rskP w
  cases hp : rskP w with
  | nil =>
    simpa using List.sortedLE_iff_pairwise.mpr (List.Pairwise.nil (R := fun x1 x2 : α ↦ x1 ≤ x2))
  | cons row rows =>
    rw [hp] at htab
    simpa using (List.isTableauRows_cons.mp htab).2.1

private lemma getD_zero_rskP_append_singleton' {α : Type*} [LinearOrder α] (w : List α) (a : α) :
    (rskP (w ++ [a])).getD 0 [] = (TauCeti.rowBump a ((rskP w).getD 0 [])).1 := by
  rw [getD_zero_eq_headD', getD_zero_eq_headD', rskP_append_singleton, TauCeti.headD_rowInsert]

private lemma list_eq_of_perm_sortedLE' {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h1 : l₁.SortedLE) (h2 : l₂.SortedLE) (hp : l₁.Perm l₂) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ hle hge ↦ le_antisymm hle hge) h1.pairwise h2.pairwise

private lemma list_eq_of_perm_sortedGE' {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h1 : l₁.SortedGE) (h2 : l₂.SortedGE) (hp : l₁.Perm l₂) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ hge hle ↦ le_antisymm hle hge) h1.pairwise h2.pairwise

private lemma sortedLE_split_le {α : Type*} [LinearOrder α] {l : List α} (hl : l.SortedLE)
    (a : α) :
    ∃ A B, l = A ++ B ∧ (∀ x ∈ A, x ≤ a) ∧ (∀ x ∈ B, a < x) ∧ A.SortedLE ∧ B.SortedLE := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, by simp, hl, hl⟩
  | cons x xs ih =>
    have hpw := List.pairwise_cons.mp hl.pairwise
    have hxs : xs.SortedLE := List.sortedLE_iff_pairwise.mpr hpw.2
    by_cases hxa : x ≤ a
    · rcases ih hxs with ⟨A, B, hEq, hA, hB, hAs, hBs⟩
      refine ⟨x :: A, B, by simp [hEq], ?_, hB, ?_, hBs⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzA
        · exact hxa
        · exact hA z hzA
      · refine List.sortedLE_iff_pairwise.mpr
          (List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hAs.pairwise⟩)
        exact hpw.1 z (by rw [hEq]; exact List.mem_append_left B hz)
    · refine ⟨[], x :: xs, rfl, by simp, ?_,
        List.sortedLE_iff_pairwise.mpr List.Pairwise.nil, hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact lt_of_not_ge hxa
      · exact lt_of_lt_of_le (lt_of_not_ge hxa) (hpw.1 z hzs)

private lemma sortedLE_split_lt {α : Type*} [LinearOrder α] {l : List α} (hl : l.SortedLE)
    (a : α) :
    ∃ A B, l = A ++ B ∧ (∀ x ∈ A, x < a) ∧ (∀ x ∈ B, a ≤ x) ∧ A.SortedLE ∧ B.SortedLE := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, by simp, hl, hl⟩
  | cons x xs ih =>
    have hpw := List.pairwise_cons.mp hl.pairwise
    have hxs : xs.SortedLE := List.sortedLE_iff_pairwise.mpr hpw.2
    by_cases hxa : x < a
    · rcases ih hxs with ⟨A, B, hEq, hA, hB, hAs, hBs⟩
      refine ⟨x :: A, B, by simp [hEq], ?_, hB, ?_, hBs⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzA
        · exact hxa
        · exact hA z hzA
      · refine List.sortedLE_iff_pairwise.mpr
          (List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hAs.pairwise⟩)
        exact hpw.1 z (by rw [hEq]; exact List.mem_append_left B hz)
    · refine ⟨[], x :: xs, rfl, by simp, ?_,
        List.sortedLE_iff_pairwise.mpr List.Pairwise.nil, hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact le_of_not_gt hxa
      · exact le_trans (le_of_not_gt hxa) (hpw.1 z hzs)

private lemma sortedLE_append {α : Type*} [LinearOrder α] {A B : List α} (hA : A.SortedLE)
    (hB : B.SortedLE) (hAB : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) : (A ++ B).SortedLE :=
  List.sortedLE_iff_pairwise.mpr (List.pairwise_append.mpr ⟨hA.pairwise, hB.pairwise, hAB⟩)

private lemma sortedLE_cons {α : Type*} [LinearOrder α] {x : α} {B : List α} (hB : B.SortedLE)
    (hxB : ∀ b ∈ B, x ≤ b) : (x :: B).SortedLE :=
  List.sortedLE_iff_pairwise.mpr (List.pairwise_cons.mpr ⟨hxB, hB.pairwise⟩)

private inductive FirstRowCouple {k : ℕ} : List (Fin k) → List (Fin k) → Prop
  | eq {r₁ r₂ : List (Fin k)} (h : r₁ = r₂) : FirstRowCouple r₁ r₂
  | plusOne {r₁ r₂ : List (Fin k)} (v : Fin k) (hv : 0 < v.val)
      (hperm : r₁.Perm (v :: r₂)) : FirstRowCouple r₁ r₂
  | swapOne {r₁ r₂ : List (Fin k)} (v w : Fin k) (hv : 0 < v.val) (hvw : v < w)
      (s : List (Fin k)) (h1 : r₁.Perm (v :: s)) (h2 : r₂.Perm (w :: s)) :
      FirstRowCouple r₁ r₂

private lemma firstRowCouple_init {k : ℕ} {R : List (Fin k)} (hR : R.SortedLE)
    {u v : Fin k} (huv : u < v) :
    FirstRowCouple
      (TauCeti.rowBump v (TauCeti.rowBump u R).1).1
      (TauCeti.rowBump u (TauCeti.rowBump v R).1).1 := by
  have hv_pos : 0 < v.val := lt_of_le_of_lt (Nat.zero_le u.val) huv
  rcases sortedLE_split_le hR u with ⟨A, BC, rfl, hA, hBC, _, hBCs⟩
  rcases sortedLE_split_le hBCs v with ⟨B, C, rfl, hB, hC, _, _⟩
  have hB_gt : ∀ b ∈ B, u < b := fun b hb ↦ hBC b (List.mem_append_left C hb)
  have hC_gt : ∀ c ∈ C, u < c := fun c hc ↦ lt_trans huv (hC c hc)
  have hA_le_v : ∀ a ∈ A, a ≤ v := fun a ha ↦ le_trans (hA a ha) huv.le
  cases B with
  | nil =>
    simp only [List.nil_append]
    cases C with
    | nil =>
      simp only [List.append_nil]
      rw [TauCeti.rowBump_of_forall_le u A hA, TauCeti.rowBump_of_forall_le v A hA_le_v,
        TauCeti.rowBump_append v A [u] hA_le_v,
        TauCeti.rowBump_of_forall_le v [u] (by simp [huv.le]),
        TauCeti.rowBump_append u A [v] hA, TauCeti.rowBump_cons_of_lt [] huv]
      simp only [List.singleton_append]
      refine FirstRowCouple.plusOne v hv_pos ?_
      have h1 : (A ++ [u, v]).Perm (A ++ v :: [u]) :=
        List.Perm.append_left A (List.Perm.swap v u [])
      exact h1.trans List.perm_middle
    | cons c C' =>
      have huc : u < c := hC_gt c (List.mem_cons_self ..)
      have hvc : v < c := hC c (List.mem_cons_self ..)
      rw [TauCeti.rowBump_append u A (c :: C') hA, TauCeti.rowBump_cons_of_lt C' huc,
        TauCeti.rowBump_append v A (c :: C') hA_le_v, TauCeti.rowBump_cons_of_lt C' hvc,
        TauCeti.rowBump_append v A (u :: C') hA_le_v, TauCeti.rowBump_cons_of_le C' huv.le,
        TauCeti.rowBump_append u A (v :: C') hA, TauCeti.rowBump_cons_of_lt C' huv]
      cases C' with
      | nil =>
        rw [TauCeti.rowBump_nil]
        refine FirstRowCouple.plusOne v hv_pos ?_
        have h1 : (A ++ [u, v]).Perm (A ++ v :: [u]) :=
          List.Perm.append_left A (List.Perm.swap v u [])
        exact h1.trans List.perm_middle
      | cons c' C'' =>
        have hvc' : v < c' := hC c' (List.mem_cons_of_mem c (List.mem_cons_self ..))
        rw [TauCeti.rowBump_cons_of_lt C'' hvc']
        refine FirstRowCouple.swapOne v c' hv_pos hvc' (A ++ u :: C'') ?_ ?_
        · have h1 : (A ++ u :: v :: C'').Perm (A ++ v :: u :: C'') :=
            List.Perm.append_left A (List.Perm.swap v u C'')
          exact h1.trans List.perm_middle
        · have h1 : (A ++ u :: c' :: C'').Perm (A ++ c' :: u :: C'') :=
            List.Perm.append_left A (List.Perm.swap c' u C'')
          exact h1.trans List.perm_middle
  | cons b B' =>
    have hub : u < b := hB_gt b (List.mem_cons_self ..)
    have hbv : b ≤ v := hB b (List.mem_cons_self ..)
    have hB'_le : ∀ z ∈ B', z ≤ v := fun z hz ↦ hB z (List.mem_cons_of_mem b hz)
    have hAuB'_le : ∀ z ∈ A ++ u :: B', z ≤ v := by
      intro z hz
      rw [List.mem_append, List.mem_cons] at hz
      rcases hz with hzA | rfl | hzB'
      · exact hA_le_v z hzA
      · exact huv.le
      · exact hB'_le z hzB'
    have hAbB'_le : ∀ z ∈ A ++ b :: B', z ≤ v := by
      intro z hz
      rw [List.mem_append, List.mem_cons] at hz
      rcases hz with hzA | rfl | hzB'
      · exact hA_le_v z hzA
      · exact hbv
      · exact hB'_le z hzB'
    have h1 : (TauCeti.rowBump u (A ++ (b :: B' ++ C))).1 = (A ++ u :: B') ++ C := by
      rw [TauCeti.rowBump_append u A (b :: B' ++ C) hA, List.cons_append,
        TauCeti.rowBump_cons_of_lt _ hub]
      simp [List.append_assoc]
    have h2 : (TauCeti.rowBump v (A ++ (b :: B' ++ C))).1 =
        (A ++ b :: B') ++ (TauCeti.rowBump v C).1 := by
      rw [← List.append_assoc, TauCeti.rowBump_append v (A ++ b :: B') C hAbB'_le]
    rw [h1, h2, TauCeti.rowBump_append v (A ++ u :: B') C hAuB'_le,
      List.append_assoc A (b :: B'),
      TauCeti.rowBump_append u A ((b :: B') ++ (TauCeti.rowBump v C).1) hA,
      List.cons_append, TauCeti.rowBump_cons_of_lt _ hub]
    exact FirstRowCouple.eq (by simp [List.append_assoc])

private lemma firstRowCouple_step_plusOne {k : ℕ} {r₁ r₂ : List (Fin k)}
    (h1 : r₁.SortedLE) (h2 : r₂.SortedLE) {v : Fin k}
    (hperm : r₁.Perm (v :: r₂)) (z : Fin k) :
    (TauCeti.rowBump z r₁).1 = (TauCeti.rowBump z r₂).1 ∨
      ∃ v' : Fin k, v ≤ v' ∧
        (TauCeti.rowBump z r₁).1.Perm (v' :: (TauCeti.rowBump z r₂).1) := by
  rcases sortedLE_split_lt h2 v with ⟨A, B, rfl, hA, hB, hAs, hBs⟩
  have hr₁_eq : r₁ = A ++ v :: B := by
    apply list_eq_of_perm_sortedLE' h1
      (sortedLE_append hAs (sortedLE_cons hBs hB) fun a ha b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hbB
        · exact (hA a ha).le
        · exact le_trans (hA a ha).le (hB b hbB))
    exact hperm.trans List.perm_middle.symm
  rw [hr₁_eq]
  rcases sortedLE_split_le hAs z with ⟨A₁, A₂, rfl, hA₁, hA₂, _, _⟩
  cases A₂ with
  | nil =>
    simp only [List.append_nil]
    by_cases hzv : z < v
    · rw [TauCeti.rowBump_append z A₁ (v :: B) hA₁, TauCeti.rowBump_cons_of_lt B hzv,
        TauCeti.rowBump_append z A₁ B hA₁]
      cases B with
      | nil =>
        rw [TauCeti.rowBump_nil]; left; simp
      | cons b B' =>
        have hvb : v ≤ b := hB b (List.mem_cons_self ..)
        rw [TauCeti.rowBump_cons_of_lt B' (lt_of_lt_of_le hzv hvb)]
        right
        refine ⟨b, hvb, ?_⟩
        have hsw : (A₁ ++ z :: b :: B').Perm (A₁ ++ b :: z :: B') :=
          List.Perm.append_left A₁ (List.Perm.swap b z B')
        exact hsw.trans List.perm_middle
    · have hvz : v ≤ z := le_of_not_gt hzv
      rw [TauCeti.rowBump_append z A₁ (v :: B) hA₁, TauCeti.rowBump_cons_of_le B hvz,
        TauCeti.rowBump_append z A₁ B hA₁]
      right
      exact ⟨v, le_rfl, List.perm_middle⟩
  | cons a A₂' =>
    have hza : z < a := hA₂ a (List.mem_cons_self ..)
    rw [List.append_assoc, TauCeti.rowBump_append z A₁ ((a :: A₂') ++ v :: B) hA₁,
      List.cons_append, TauCeti.rowBump_cons_of_lt _ hza,
      List.append_assoc, TauCeti.rowBump_append z A₁ ((a :: A₂') ++ B) hA₁,
      List.cons_append, TauCeti.rowBump_cons_of_lt _ hza]
    right
    refine ⟨v, le_rfl, ?_⟩
    simpa [List.append_assoc] using List.perm_middle (l₁ := A₁ ++ z :: A₂') (a := v) (l₂ := B)

private lemma firstRowCouple_step_swapOne {k : ℕ} {r₁ r₂ : List (Fin k)}
    (h1 : r₁.SortedLE) (h2 : r₂.SortedLE) {v w : Fin k} (hvw : v < w)
    {s : List (Fin k)} (hp1 : r₁.Perm (v :: s)) (hp2 : r₂.Perm (w :: s)) (z : Fin k) :
    (TauCeti.rowBump z r₁).1 = (TauCeti.rowBump z r₂).1 ∨
      (TauCeti.rowBump z r₁).1.Perm (v :: (TauCeti.rowBump z r₂).1) ∨
      (∃ v' w' : Fin k, v ≤ v' ∧ w ≤ w' ∧ v' < w' ∧
        ∃ s', (TauCeti.rowBump z r₁).1.Perm (v' :: s') ∧
          (TauCeti.rowBump z r₂).1.Perm (w' :: s')) := by
  set s₀ := r₁.erase v
  have hv_mem : v ∈ r₁ := hp1.symm.subset (List.mem_cons_self ..)
  have hs₀_sorted : s₀.SortedLE :=
    List.sortedLE_iff_pairwise.mpr (h1.pairwise.sublist List.erase_sublist)
  have hs₀_perm : s₀.Perm s :=
    (List.perm_cons v).mp ((List.perm_cons_erase hv_mem).symm.trans hp1)
  rcases sortedLE_split_lt hs₀_sorted v with ⟨A, BC, hs₀_eq, hA, hBC, hAs, hBCs⟩
  rcases sortedLE_split_lt hBCs w with ⟨B, C, hBC_eq, hB, hC, hBs, hCs⟩
  have hs₀_eq' : s₀ = A ++ B ++ C := by rw [hs₀_eq, hBC_eq, List.append_assoc]
  have hB_ge : ∀ b ∈ B, v ≤ b := fun b hb ↦ hBC b (by rw [hBC_eq]; exact List.mem_append_left C hb)
  have hA_lt_w : ∀ a ∈ A, a < w := fun a ha ↦ lt_trans (hA a ha) hvw
  have hr₁_eq : r₁ = A ++ v :: B ++ C := by
    apply list_eq_of_perm_sortedLE' h1
    · refine sortedLE_append (sortedLE_append hAs (sortedLE_cons hBs hB_ge) fun a ha x hx ↦ ?_) hCs
        fun x hx c hc ↦ ?_
      · rcases List.mem_cons.mp hx with rfl | hxB
        · exact (hA a ha).le
        · exact le_trans (hA a ha).le (hB_ge x hxB)
      · rw [List.mem_append, List.mem_cons] at hx
        rcases hx with hxA | rfl | hxB
        · exact le_trans (hA_lt_w x hxA).le (hC c hc)
        · exact le_trans hvw.le (hC c hc)
        · exact le_trans (hB x hxB).le (hC c hc)
    · have hp : r₁.Perm (v :: s₀) := List.perm_cons_erase hv_mem
      rw [hs₀_eq'] at hp
      exact hp.trans (by
        have hmid : (v :: (A ++ (B ++ C))).Perm (A ++ v :: (B ++ C)) := List.perm_middle.symm
        simpa [List.append_assoc] using hmid)
  have hr₂_eq : r₂ = A ++ B ++ w :: C := by
    apply list_eq_of_perm_sortedLE' h2
    · refine sortedLE_append (sortedLE_append hAs hBs fun a ha b hb ↦
        le_trans (hA a ha).le (hB_ge b hb)) (sortedLE_cons hCs hC) fun x hx y hy ↦ ?_
      have hxw : x ≤ w := by
        rcases List.mem_append.mp hx with hxA | hxB
        · exact (hA_lt_w x hxA).le
        · exact (hB x hxB).le
      rcases List.mem_cons.mp hy with rfl | hyC
      · exact hxw
      · exact le_trans hxw (hC y hyC)
    · have hp : r₂.Perm (w :: s₀) := hp2.trans (List.Perm.cons w hs₀_perm.symm)
      rw [hs₀_eq'] at hp
      exact hp.trans List.perm_middle.symm
  rw [hr₁_eq, hr₂_eq]
  rcases sortedLE_split_le hAs z with ⟨A₁, A₂, rfl, hA₁, hA₂, _, _⟩
  cases A₂ with
  | nil =>
    simp only [List.append_nil]
    by_cases hzv : z < v
    · rw [List.append_assoc, TauCeti.rowBump_append z A₁ (v :: B ++ C) hA₁,
        List.cons_append, TauCeti.rowBump_cons_of_lt _ hzv,
        List.append_assoc, TauCeti.rowBump_append z A₁ (B ++ w :: C) hA₁]
      cases B with
      | nil =>
        simp only [List.nil_append]
        rw [TauCeti.rowBump_cons_of_lt C (lt_trans hzv hvw)]
        left; rfl
      | cons b B' =>
        have hvb : v ≤ b := hB_ge b (List.mem_cons_self ..)
        have hbw : b < w := hB b (List.mem_cons_self ..)
        rw [show b :: B' ++ w :: C = b :: (B' ++ w :: C) from rfl,
          TauCeti.rowBump_cons_of_lt _ (lt_of_lt_of_le hzv hvb)]
        right; right
        refine ⟨b, w, hvb, le_rfl, hbw, A₁ ++ z :: B' ++ C, ?_, ?_⟩
        · have h1 : (A₁ ++ z :: b :: (B' ++ C)).Perm (A₁ ++ b :: z :: (B' ++ C)) :=
            List.Perm.append_left A₁ (List.Perm.swap b z (B' ++ C))
          simpa [List.append_assoc] using h1.trans List.perm_middle
        · simpa [List.append_assoc] using
            List.perm_middle (l₁ := A₁ ++ z :: B') (a := w) (l₂ := C)
    · have hvz : v ≤ z := le_of_not_gt hzv
      by_cases hzw : z < w
      · rcases sortedLE_split_le hBs z with ⟨B₁, B₂, rfl, hB₁, hB₂, _, _⟩
        have hAvB₁ : ∀ x ∈ A₁ ++ v :: B₁, x ≤ z := by
          intro x hx
          rw [List.mem_append, List.mem_cons] at hx
          rcases hx with hxA | rfl | hxB
          · exact hA₁ x hxA
          · exact hvz
          · exact hB₁ x hxB
        have hAB₁ : ∀ x ∈ A₁ ++ B₁, x ≤ z := fun x hx ↦
          (List.mem_append.mp hx).elim (hA₁ x) (hB₁ x)
        have h1eq : A₁ ++ v :: (B₁ ++ B₂) ++ C = (A₁ ++ v :: B₁) ++ (B₂ ++ C) := by
          simp [List.append_assoc]
        have h2eq : A₁ ++ (B₁ ++ B₂) ++ w :: C = (A₁ ++ B₁) ++ (B₂ ++ w :: C) := by
          simp [List.append_assoc]
        rw [h1eq, h2eq, TauCeti.rowBump_append z _ _ hAvB₁, TauCeti.rowBump_append z _ _ hAB₁]
        cases B₂ with
        | nil =>
          simp only [List.nil_append]
          rw [TauCeti.rowBump_cons_of_lt C hzw]
          cases C with
          | nil =>
            rw [TauCeti.rowBump_nil]
            right; left
            simp [List.append_assoc]
          | cons c C' =>
            have hwc : w ≤ c := hC c (List.mem_cons_self ..)
            rw [TauCeti.rowBump_cons_of_lt C' (lt_of_lt_of_le hzw hwc)]
            right; right
            refine ⟨v, c, le_rfl, hwc, lt_of_lt_of_le hvw hwc, A₁ ++ B₁ ++ z :: C', ?_, ?_⟩
            · simp [List.append_assoc]
            · have h1 : (A₁ ++ B₁ ++ z :: c :: C').Perm (A₁ ++ B₁ ++ c :: z :: C') :=
                List.Perm.append_left (A₁ ++ B₁) (List.Perm.swap c z C')
              exact h1.trans List.perm_middle
        | cons b B₂' =>
          have hzb : z < b := hB₂ b (List.mem_cons_self ..)
          rw [List.cons_append, TauCeti.rowBump_cons_of_lt _ hzb,
            List.cons_append, TauCeti.rowBump_cons_of_lt _ hzb]
          right; right
          refine ⟨v, w, le_rfl, le_rfl, hvw, A₁ ++ B₁ ++ z :: B₂' ++ C, ?_, ?_⟩
          · simp [List.append_assoc]
          · have hmid := List.perm_middle (l₁ := A₁ ++ B₁ ++ z :: B₂') (a := w) (l₂ := C)
            simpa [List.append_assoc] using hmid
      · have hwz : w ≤ z := le_of_not_gt hzw
        have hAvB : ∀ x ∈ A₁ ++ v :: B, x ≤ z := by
          intro x hx
          rw [List.mem_append, List.mem_cons] at hx
          rcases hx with hxA | rfl | hxB
          · exact hA₁ x hxA
          · exact hvz
          · exact le_trans (hB x hxB).le hwz
        have hAB : ∀ x ∈ A₁ ++ B, x ≤ z := fun x hx ↦
          (List.mem_append.mp hx).elim (hA₁ x) (fun h ↦ le_trans (hB x h).le hwz)
        rw [TauCeti.rowBump_append z (A₁ ++ v :: B) C hAvB,
          TauCeti.rowBump_append z (A₁ ++ B) (w :: C) hAB, TauCeti.rowBump_cons_of_le C hwz]
        right; right
        refine ⟨v, w, le_rfl, le_rfl, hvw, A₁ ++ B ++ (TauCeti.rowBump z C).1, ?_, ?_⟩
        · simp [List.append_assoc]
        · exact List.perm_middle
  | cons a A₂' =>
    have hza : z < a := hA₂ a (List.mem_cons_self ..)
    have h1eq : (A₁ ++ a :: A₂') ++ v :: B ++ C = A₁ ++ a :: (A₂' ++ v :: B ++ C) := by
      simp [List.append_assoc]
    have h2eq : (A₁ ++ a :: A₂') ++ B ++ w :: C = A₁ ++ a :: (A₂' ++ B ++ w :: C) := by
      simp [List.append_assoc]
    rw [h1eq, h2eq, TauCeti.rowBump_append z A₁ _ hA₁, TauCeti.rowBump_cons_of_lt _ hza,
      TauCeti.rowBump_append z A₁ _ hA₁, TauCeti.rowBump_cons_of_lt _ hza]
    right; right
    refine ⟨v, w, le_rfl, le_rfl, hvw, A₁ ++ z :: A₂' ++ B ++ C, ?_, ?_⟩
    · have hmid := List.perm_middle (l₁ := A₁ ++ z :: A₂') (a := v) (l₂ := B ++ C)
      simpa [List.append_assoc] using hmid
    · have hmid := List.perm_middle (l₁ := A₁ ++ z :: A₂' ++ B) (a := w) (l₂ := C)
      simpa [List.append_assoc] using hmid

/-! ### Eventual first-row equality and bubble-sort merging -/

private def FirstRowFlushes {k : ℕ} (x : ℕ → Fin k) : Prop :=
  ∀ ℓ : Fin k, 0 < ℓ.val → ∀ q, ∃ N ≥ q, firstRowCount ℓ (initSeg x N) = 0

private lemma firstRowFlushes_of_mem_flushingSet {k : ℕ} {x : ℕ → Fin k}
    (hx : x ∈ flushingSet k) : FirstRowFlushes x := fun ℓ hℓ q ↦ by
  have hk : 0 < k := lt_trans hℓ ℓ.isLt
  rcases (mem_flushingSet_iff.mp hx).1 0 hk ℓ hℓ q with ⟨N, hN, h0⟩
  exact ⟨N, hN, by rw [firstRowCount_def, ← rowCount_def]; exact h0⟩

private lemma exists_row0_eq_of_firstRowCouple {k : ℕ} {x y : ℕ → Fin k}
    (hx : FirstRowFlushes x) {j : ℕ} (htail : wordTail x j = wordTail y j)
    (hc : FirstRowCouple ((rskP (initSeg x j)).getD 0 []) ((rskP (initSeg y j)).getD 0 [])) :
    ∃ N ≥ j, (rskP (initSeg x N)).getD 0 [] = (rskP (initSeg y N)).getD 0 [] := by
  have hplus : ∀ d : ℕ, ∀ m ≥ j, ∀ v : Fin k, 0 < v.val → k - v.val ≤ d →
      ((rskP (initSeg x m)).getD 0 []).Perm (v :: (rskP (initSeg y m)).getD 0 []) →
      ∃ N ≥ m, (rskP (initSeg x N)).getD 0 [] = (rskP (initSeg y N)).getD 0 [] := by
    intro d
    induction d with
    | zero => intro m _ v _ hle _; omega
    | succ d ih =>
      intro m hm v hv hle hperm
      by_contra hno
      have hstay : ∀ t ≥ m,
          ((rskP (initSeg x t)).getD 0 []).Perm (v :: (rskP (initSeg y t)).getD 0 []) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact hperm
        | succ t ht iht =>
          have hxy : x t = y t := wordTail_eq_iff.mp htail t (le_trans hm ht)
          have hstep := firstRowCouple_step_plusOne (getD_zero_rskP_sortedLE' _)
            (getD_zero_rskP_sortedLE' _) iht (x t)
          rw [← getD_zero_rskP_append_singleton', ← initSeg_succ, hxy,
            ← getD_zero_rskP_append_singleton', ← initSeg_succ] at hstep
          rcases hstep with heq | ⟨v', hvv', hp'⟩
          · exact absurd ⟨t + 1, Nat.le_succ_of_le ht, heq⟩ hno
          · by_cases hEqv : v' = v
            · rwa [hEqv] at hp'
            · have hltv : v < v' := lt_of_le_of_ne hvv' (Ne.symm hEqv)
              rcases ih (t + 1) (le_trans hm (Nat.le_succ_of_le ht)) v'
                (lt_trans hv hltv) (by have : v.val < v'.val := hltv; omega) hp' with ⟨N, hN, hEq⟩
              exact absurd ⟨N, le_trans (Nat.le_succ_of_le ht) hN, hEq⟩ hno
      rcases hx v hv m with ⟨t, hmt, ht0⟩
      have hmem : v ∈ (rskP (initSeg x t)).getD 0 [] :=
        (hstay t hmt).symm.subset (List.mem_cons_self ..)
      have hpos : 0 < firstRowCount v (initSeg x t) := by
        rw [firstRowCount_def]; exact List.count_pos_iff.mpr hmem
      omega
  have hswap : ∀ d : ℕ, ∀ m ≥ j, ∀ v w : Fin k, 0 < v.val → v < w →
      (k - v.val) + (k - w.val) ≤ d →
      (∃ s, ((rskP (initSeg x m)).getD 0 []).Perm (v :: s) ∧
        ((rskP (initSeg y m)).getD 0 []).Perm (w :: s)) →
      ∃ N ≥ m, (rskP (initSeg x N)).getD 0 [] = (rskP (initSeg y N)).getD 0 [] := by
    intro d
    induction d with
    | zero => intro m _ v w _ _ hle _; omega
    | succ d ih =>
      intro m hm v w hv hvw hle hs
      by_contra hno
      have hstay : ∀ t ≥ m,
          ∃ s, ((rskP (initSeg x t)).getD 0 []).Perm (v :: s) ∧
            ((rskP (initSeg y t)).getD 0 []).Perm (w :: s) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact hs
        | succ t ht iht =>
          rcases iht with ⟨s, hp1, hp2⟩
          have hxy : x t = y t := wordTail_eq_iff.mp htail t (le_trans hm ht)
          have hstep := firstRowCouple_step_swapOne (getD_zero_rskP_sortedLE' _)
            (getD_zero_rskP_sortedLE' _) hvw hp1 hp2 (x t)
          rw [← getD_zero_rskP_append_singleton', ← initSeg_succ, hxy,
            ← getD_zero_rskP_append_singleton', ← initSeg_succ] at hstep
          rcases hstep with heq | hpl | ⟨v', w', hvv', hww', hv'w', s', hp1', hp2'⟩
          · exact absurd ⟨t + 1, Nat.le_succ_of_le ht, heq⟩ hno
          · rcases hplus (k - v.val) (t + 1) (le_trans hm (Nat.le_succ_of_le ht)) v hv le_rfl hpl
              with ⟨N, hN, hEq⟩
            exact absurd ⟨N, le_trans (Nat.le_succ_of_le ht) hN, hEq⟩ hno
          · by_cases hEq : v' = v ∧ w' = w
            · rw [hEq.1] at hp1'
              rw [hEq.2] at hp2'
              exact ⟨s', hp1', hp2'⟩
            · have hlt : (k - v'.val) + (k - w'.val) ≤ d := by
                have h1 : v.val ≤ v'.val := hvv'
                have h2 : w.val ≤ w'.val := hww'
                have hne : v.val < v'.val ∨ w.val < w'.val := by
                  by_contra hnot
                  push Not at hnot
                  exact hEq ⟨Fin.ext (le_antisymm hnot.1 h1), Fin.ext (le_antisymm hnot.2 h2)⟩
                omega
              rcases ih (t + 1) (le_trans hm (Nat.le_succ_of_le ht)) v' w'
                (lt_of_lt_of_le hv hvv') hv'w' hlt ⟨s', hp1', hp2'⟩ with ⟨N, hN, hEq⟩
              exact absurd ⟨N, le_trans (Nat.le_succ_of_le ht) hN, hEq⟩ hno
      rcases hx v hv m with ⟨t, hmt, ht0⟩
      rcases hstay t hmt with ⟨s, hp1, _⟩
      have hmem : v ∈ (rskP (initSeg x t)).getD 0 [] := hp1.symm.subset (List.mem_cons_self ..)
      have hpos : 0 < firstRowCount v (initSeg x t) := by
        rw [firstRowCount_def]; exact List.count_pos_iff.mpr hmem
      omega
  cases hc with
  | eq h => exact ⟨j, le_rfl, h⟩
  | plusOne v hv hperm => exact hplus (k - v.val) j le_rfl v hv le_rfl hperm
  | swapOne v w hv hvw s hp1 hp2 =>
    exact hswap ((k - v.val) + (k - w.val)) j le_rfl v w hv hvw le_rfl ⟨s, hp1, hp2⟩

private lemma row0_eq_forall_of_eq_and_tail {α : Type*} [LinearOrder α] {x y : ℕ → α} {N : ℕ}
    (h0 : (rskP (initSeg x N)).getD 0 [] = (rskP (initSeg y N)).getD 0 [])
    (htail : wordTail x N = wordTail y N) :
    ∀ j ≥ N, (rskP (initSeg x j)).getD 0 [] = (rskP (initSeg y j)).getD 0 [] := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h0
  | succ j hj ih =>
    rw [initSeg_succ, initSeg_succ, getD_zero_rskP_append_singleton',
      getD_zero_rskP_append_singleton', ih, wordTail_eq_iff.mp htail j hj]

private def swapAdj {α : Type*} (x : ℕ → α) (i : ℕ) : ℕ → α :=
  fun j ↦ if j = i then x (i + 1) else if j = i + 1 then x i else x j

private lemma firstRow_merge_swapAdj {k : ℕ} {x : ℕ → Fin k} (hx : FirstRowFlushes x)
    {i : ℕ} (hlt : x i < x (i + 1)) :
    (∃ N ≥ i + 2, ∀ j ≥ N,
      (rskP (initSeg x j)).getD 0 [] = (rskP (initSeg (swapAdj x i) j)).getD 0 []) ∧
    FirstRowFlushes (swapAdj x i) := by
  set y := swapAdj x i
  have hseg : initSeg y i = initSeg x i := by
    rw [initSeg_eq_iff]
    intro j hj
    have h1 : j ≠ i := by omega
    have h2 : j ≠ i + 1 := by omega
    simp [y, swapAdj, h1, h2]
  have hyi : y i = x (i + 1) := by simp [y, swapAdj]
  have hyi1 : y (i + 1) = x i := by simp [y, swapAdj]
  have htail : wordTail x (i + 2) = wordTail y (i + 2) := by
    rw [wordTail_eq_iff]
    intro j hj
    have h1 : j ≠ i := by omega
    have h2 : j ≠ i + 1 := by omega
    simp [y, swapAdj, h1, h2]
  have hc : FirstRowCouple ((rskP (initSeg x (i + 2))).getD 0 [])
      ((rskP (initSeg y (i + 2))).getD 0 []) := by
    rw [show i + 2 = (i + 1) + 1 by rfl, initSeg_succ, initSeg_succ, initSeg_succ, initSeg_succ,
      getD_zero_rskP_append_singleton', getD_zero_rskP_append_singleton',
      getD_zero_rskP_append_singleton', getD_zero_rskP_append_singleton', hseg, hyi, hyi1]
    exact firstRowCouple_init (getD_zero_rskP_sortedLE' _) hlt
  rcases exists_row0_eq_of_firstRowCouple hx htail hc with ⟨N, hN, h0⟩
  have htailN : wordTail x N = wordTail y N :=
    wordTail_eq_iff.mpr fun j hj ↦ wordTail_eq_iff.mp htail j (le_trans hN hj)
  have hall := row0_eq_forall_of_eq_and_tail h0 htailN
  refine ⟨⟨N, hN, hall⟩, fun ℓ hℓ q ↦ ?_⟩
  rcases hx ℓ hℓ (max N q) with ⟨M, hM, hM0⟩
  refine ⟨M, le_trans (le_max_right N q) hM, ?_⟩
  rw [firstRowCount_def, ← hall M (le_trans (le_max_left N q) hM), ← firstRowCount_def]
  exact hM0

private def ascInvCount {k : ℕ} (n : ℕ) (x : ℕ → Fin k) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter fun p ↦ p.1 < p.2 ∧ x p.1 < x p.2).card

private lemma exists_adj_asc_of_ascInvCount_pos {k : ℕ} {n : ℕ} {x : ℕ → Fin k}
    (hpos : 0 < ascInvCount n x) : ∃ i, i + 1 < n ∧ x i < x (i + 1) := by
  by_contra hno
  push Not at hno
  have hanti : ∀ i j, i ≤ j → j < n → x j ≤ x i := by
    intro i j hij hjn
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact le_trans (hno j hjn) (ih (Nat.lt_of_succ_lt hjn))
  have hemp : ((Finset.range n ×ˢ Finset.range n).filter
      fun p ↦ p.1 < p.2 ∧ x p.1 < x p.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨_, hp2⟩
    intro ⟨hlt, hlt_x⟩
    exact not_lt_of_ge (hanti p.1 p.2 hlt.le (Finset.mem_range.mp hp2)) hlt_x
  rw [ascInvCount, hemp, Finset.card_empty] at hpos
  omega

private lemma ascInvCount_swapAdj_lt {k : ℕ} {n i : ℕ} (hi : i + 1 < n) {x : ℕ → Fin k}
    (hlt : x i < x (i + 1)) : ascInvCount n (swapAdj x i) < ascInvCount n x := by
  set Sx := (Finset.range n ×ˢ Finset.range n).filter fun p ↦ p.1 < p.2 ∧ x p.1 < x p.2
  set Sy := (Finset.range n ×ˢ Finset.range n).filter
    fun p ↦ p.1 < p.2 ∧ swapAdj x i p.1 < swapAdj x i p.2
  let τ : ℕ → ℕ := fun j ↦ if j = i then i + 1 else if j = i + 1 then i else j
  have hτ_inv : ∀ j, τ (τ j) = j := fun j ↦ by dsimp [τ]; split_ifs <;> omega
  have hτ_x : ∀ j, x (τ j) = swapAdj x i j := fun j ↦ by
    dsimp [τ, swapAdj]; split_ifs <;> rfl
  let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (τ p.1, τ p.2)
  have hf_sub : Sy.image f ⊆ Sx.erase (i, i + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [Sy, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hp12, hlt_p⟩
    have hnot_pair : ¬ (p.1 = i ∧ p.2 = i + 1) := by
      rintro ⟨h1, h2⟩
      rw [h1, h2] at hlt_p
      simp only [swapAdj, ↓reduceIte, show i + 1 ≠ i by omega] at hlt_p
      exact not_lt_of_gt hlt hlt_p
    refine Finset.mem_erase.mpr
      ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_, ?_⟩⟩
    · intro heq
      have h1 : τ p.1 = i := congrArg Prod.fst heq
      have h2 : τ p.2 = i + 1 := congrArg Prod.snd heq
      have : p.1 = i + 1 ∧ p.2 = i := by
        dsimp [τ] at h1 h2; split_ifs at h1 <;> split_ifs at h2 <;> omega
      omega
    · simp only [Finset.mem_range, f, τ]; split_ifs <;> omega
    · simp only [Finset.mem_range, f, τ]; split_ifs <;> omega
    · dsimp only [f, τ]; split_ifs <;> omega
    · simpa only [f, hτ_x] using hlt_p
  have hf_inj : Set.InjOn f (Sy : Set (ℕ × ℕ)) := fun p₁ _ p₂ _ h ↦
    Prod.ext (by have := congrArg Prod.fst h; simpa [f, hτ_inv] using congrArg τ this)
      (by have := congrArg Prod.snd h; simpa [f, hτ_inv] using congrArg τ this)
  have hmem : (i, i + 1) ∈ Sx := by
    simp only [Sx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, hi⟩, Nat.lt_succ_self i, hlt⟩
  calc
    ascInvCount n (swapAdj x i) = (Sy.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (Sx.erase (i, i + 1)).card := Finset.card_le_card hf_sub
    _ < Sx.card := Finset.card_erase_lt_of_mem hmem

private lemma swapAdj_eq_fin_swap {α : Type*} {n i : ℕ} (hi : i + 1 < n) (x : ℕ → α)
    (a : Fin n) :
    swapAdj x i a = x (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ a) := by
  dsimp only [swapAdj]
  by_cases ha1 : a.val = i
  · have hEq : a = ⟨i, by omega⟩ := Fin.ext ha1
    rw [hEq]; simp
  · by_cases ha2 : a.val = i + 1
    · have hEq : a = ⟨i + 1, hi⟩ := Fin.ext ha2
      rw [hEq]; simp
    · have hne1 : a ≠ ⟨i, by omega⟩ := fun h ↦ ha1 (congrArg Fin.val h)
      have hne2 : a ≠ ⟨i + 1, hi⟩ := fun h ↦ ha2 (congrArg Fin.val h)
      simp [ha1, ha2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private lemma initSeg_perm_of_equiv {k n : ℕ} {u v : ℕ → Fin k} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, v i = u (σ i)) : (initSeg v n).Perm (initSeg u n) := by
  rw [List.perm_iff_count]
  intro a
  have hcount : ∀ z : ℕ → Fin k,
      (initSeg z n).count a = (Finset.univ.filter fun i : Fin n ↦ z i = a).card := fun z ↦ by
    have h1 : ∀ m : ℕ, (initSeg z m).count a =
        ((Finset.range m).filter (fun i ↦ z i = a)).card := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [initSeg_succ, List.count_append, ih, Finset.range_add_one, Finset.filter_insert]
        by_cases hm : z m = a
        · simp only [hm, ↓reduceIte, List.count_singleton_self]
          rw [Finset.card_insert_of_notMem (by simp)]
        · simp [hm]
    rw [h1 n]
    refine Finset.card_bij (fun i _ ↦ (⟨i, ?_⟩ : Fin n)) ?_ ?_ ?_
    · exact Finset.mem_range.mp (Finset.mem_filter.mp ‹_›).1
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hi).2
    · intro _ _ _ _ h; exact congrArg Fin.val h
    · intro i hi
      exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
        (Finset.mem_filter.mp hi).2⟩, Fin.ext rfl⟩
  rw [hcount v, hcount u]
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [← hσ i]
  · intro _ _ _ _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hσ (σ.symm j), σ.apply_symm_apply]; exact hj

private lemma exists_desc_sort_perm_and_merge {k : ℕ} {x : ℕ → Fin k} (hx : FirstRowFlushes x)
    (n : ℕ) :
    ∃ (y : ℕ → Fin k) (σ : Equiv.Perm (Fin n)),
      (initSeg y n).SortedGE ∧
      (∀ i : Fin n, y i = x (σ i)) ∧
      wordTail y n = wordTail x n ∧
      ∃ N ≥ n, ∀ j ≥ N, (rskP (initSeg x j)).getD 0 [] = (rskP (initSeg y j)).getD 0 [] := by
  have hmain : ∀ d : ℕ, ∀ x : ℕ → Fin k, FirstRowFlushes x → ascInvCount n x ≤ d →
      ∃ (y : ℕ → Fin k) (σ : Equiv.Perm (Fin n)),
        (initSeg y n).SortedGE ∧
        (∀ i : Fin n, y i = x (σ i)) ∧
        wordTail y n = wordTail x n ∧
        ∃ N ≥ n, ∀ j ≥ N, (rskP (initSeg x j)).getD 0 [] = (rskP (initSeg y j)).getD 0 [] := by
    intro d
    induction d with
    | zero =>
      intro x _ hd
      have h0 : ascInvCount n x = 0 := Nat.eq_zero_of_le_zero hd
      have hge : (initSeg x n).SortedGE := by
        rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
        intro a b ha hb hab
        rw [getElem_initSeg, getElem_initSeg]
        rw [length_initSeg] at ha hb
        by_contra hlt
        have hmem : (a, b) ∈ (Finset.range n ×ˢ Finset.range n).filter
            fun p ↦ p.1 < p.2 ∧ x p.1 < x p.2 := by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨ha, hb⟩, hab, lt_of_not_ge hlt⟩
        have hpos : 0 < ascInvCount n x := Finset.card_pos.mpr ⟨(a, b), hmem⟩
        omega
      exact ⟨x, 1, hge, fun _ ↦ rfl, rfl, n, le_rfl, fun _ _ ↦ rfl⟩
    | succ d ih =>
      intro x hx hd
      by_cases h0 : ascInvCount n x = 0
      · exact ih x hx (by omega)
      · rcases exists_adj_asc_of_ascInvCount_pos (Nat.pos_of_ne_zero h0) with ⟨i, hi, hlt⟩
        have hinv_lt : ascInvCount n (swapAdj x i) ≤ d :=
          Nat.le_of_lt_succ (lt_of_lt_of_le (ascInvCount_swapAdj_lt hi hlt) hd)
        rcases firstRow_merge_swapAdj hx hlt with ⟨⟨N₁, hN₁, hmerge1⟩, hfl_s⟩
        rcases ih (swapAdj x i) hfl_s hinv_lt with
          ⟨y, σ, hy_ge, hy_perm, hy_tail, N₂, hN₂, hmerge2⟩
        let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
        refine ⟨y, σ.trans τ, hy_ge,
          fun a ↦ by rw [hy_perm a, swapAdj_eq_fin_swap hi x (σ a)]; rfl, ?_,
          max N₁ (max N₂ n), le_trans (le_max_right N₂ n) (le_max_right N₁ _), fun j hj ↦ ?_⟩
        · rw [hy_tail, wordTail_eq_iff]
          intro j hj
          have h1 : j ≠ i := by omega
          have h2 : j ≠ i + 1 := by omega
          simp [swapAdj, h1, h2]
        · exact (hmerge1 j (le_trans (le_max_left _ _) hj)).trans
            (hmerge2 j (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hj)))
  exact hmain (ascInvCount n x) x hx le_rfl

private lemma exists_perm_of_deFinettiRel {k n : ℕ} {x y : ℕ → Fin k} (h : deFinettiRel n x y) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, y i = x (σ i) := by
  have hsort : ∀ d : ℕ, ∀ u : ℕ → Fin k, ascInvCount n u ≤ d →
      ∃ (v : ℕ → Fin k) (σ : Equiv.Perm (Fin n)),
        (initSeg v n).SortedGE ∧ ∀ i : Fin n, v i = u (σ i) := by
    intro d
    induction d with
    | zero =>
      intro u hd
      have h0 : ascInvCount n u = 0 := Nat.eq_zero_of_le_zero hd
      refine ⟨u, 1, ?_, fun _ ↦ rfl⟩
      rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
      intro a b ha hb hab
      rw [getElem_initSeg, getElem_initSeg]
      rw [length_initSeg] at ha hb
      by_contra hlt
      have hmem : (a, b) ∈ (Finset.range n ×ˢ Finset.range n).filter
          fun p ↦ p.1 < p.2 ∧ u p.1 < u p.2 := by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨ha, hb⟩, hab, lt_of_not_ge hlt⟩
      have hpos : 0 < ascInvCount n u := Finset.card_pos.mpr ⟨(a, b), hmem⟩
      omega
    | succ d ih =>
      intro u hd
      by_cases h0 : ascInvCount n u = 0
      · exact ih u (by omega)
      · rcases exists_adj_asc_of_ascInvCount_pos (Nat.pos_of_ne_zero h0) with ⟨i, hi, hlt⟩
        rcases ih (swapAdj u i)
          (Nat.le_of_lt_succ (lt_of_lt_of_le (ascInvCount_swapAdj_lt hi hlt) hd)) with
          ⟨v, σ, hv_ge, hv_p⟩
        let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
        exact ⟨v, σ.trans τ, hv_ge,
          fun a ↦ by rw [hv_p a, swapAdj_eq_fin_swap hi u (σ a)]; rfl⟩
  rcases hsort (ascInvCount n x) x le_rfl with ⟨x', σx, hx'_ge, hx'_p⟩
  rcases hsort (ascInvCount n y) y le_rfl with ⟨y', σy, hy'_ge, hy'_p⟩
  have hEq_init : initSeg x' n = initSeg y' n :=
    list_eq_of_perm_sortedGE' hx'_ge hy'_ge
      ((initSeg_perm_of_equiv σx hx'_p).trans ((deFinettiRel_iff n x y).mp h).2 |>.trans
        (initSeg_perm_of_equiv σy hy'_p).symm)
  refine ⟨σy.symm.trans σx, fun i ↦ ?_⟩
  have h1 : x' (σy.symm i) = y' (σy.symm i) :=
    initSeg_eq_iff.mp hEq_init (σy.symm i).val (σy.symm i).isLt
  have h2 := hy'_p (σy.symm i)
  have h3 := hx'_p (σy.symm i)
  simp only [Equiv.apply_symm_apply] at h2
  rw [← h2, ← h1, h3]
  rfl

private lemma firstRow_merge_of_deFinettiRel {k : ℕ} {x y : ℕ → Fin k}
    (hx : FirstRowFlushes x) (hy : FirstRowFlushes y) {n : ℕ} (h : deFinettiRel n x y) :
    ∃ N ≥ n, ∀ j ≥ N, (rskP (initSeg x j)).getD 0 [] = (rskP (initSeg y j)).getD 0 [] := by
  rcases exists_desc_sort_perm_and_merge hx n with ⟨x', σx, hx'_ge, hx'_p, hx'_tail, N₁, hN₁, hm1⟩
  rcases exists_desc_sort_perm_and_merge hy n with ⟨y', σy, hy'_ge, hy'_p, hy'_tail, N₂, hN₂, hm2⟩
  have hEq_init : initSeg x' n = initSeg y' n :=
    list_eq_of_perm_sortedGE' hx'_ge hy'_ge
      ((initSeg_perm_of_equiv σx hx'_p).trans ((deFinettiRel_iff n x y).mp h).2 |>.trans
        (initSeg_perm_of_equiv σy hy'_p).symm)
  have hxy' : x' = y' := by
    funext i
    by_cases hin : i < n
    · exact initSeg_eq_iff.mp hEq_init i hin
    · exact wordTail_eq_iff.mp
        (hx'_tail.trans (((deFinettiRel_iff n x y).mp h).1.trans hy'_tail.symm))
        i (le_of_not_gt hin)
  refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left N₁ N₂), fun j hj ↦ ?_⟩
  rw [hm1 j (le_trans (le_max_left N₁ N₂) hj), hm2 j (le_trans (le_max_right N₁ N₂) hj), hxy']

/-! ### Row-by-row merging and Lemma 4 -/

private lemma lemma_definetti_rskP_on_flushingSet {k : ℕ} :
    ∀ {x y : ℕ → Fin k}, x ∈ flushingSet k → y ∈ flushingSet k → ∀ {n : ℕ},
      deFinettiRel n x y →
        ∃ N ≥ n, rskP (initSeg x N) = rskP (initSeg y N) ∧ wordTail x N = wordTail y N := by
  induction k with
  | zero => intro x _ _ _ _ _; exact Fin.elim0 (x 0)
  | succ k ih =>
    intro x y hx hy n hdef
    by_cases hk0 : k = 0
    · subst hk0
      have hxy : x = y := funext fun i ↦ Fin.ext (by omega)
      subst hxy; exact ⟨n, le_rfl, rfl, rfl⟩
    have hk : 0 < k := Nat.pos_of_ne_zero hk0
    rcases firstRow_merge_of_deFinettiRel (firstRowFlushes_of_mem_flushingSet hx)
      (firstRowFlushes_of_mem_flushingSet hy) hdef with ⟨N₀, hnN₀, hrow0⟩
    have hperm_N₀ : (initSeg x N₀).Perm (initSeg y N₀) := by
      clear hrow0
      induction N₀, hnN₀ using Nat.le_induction with
      | base => exact ((deFinettiRel_iff n x y).mp hdef).2
      | succ m hnm ihm =>
        rw [initSeg_succ, initSeg_succ,
          wordTail_eq_iff.mp ((deFinettiRel_iff n x y).mp hdef).1 m hnm]
        exact ihm.append_right _
    have htail_N₀ : wordTail x N₀ = wordTail y N₀ :=
      wordTail_eq_iff.mpr fun j hj ↦
        wordTail_eq_iff.mp ((deFinettiRel_iff n x y).mp hdef).1 j (le_trans hnN₀ hj)
    have hb_perm : (bumpOnce (initSeg x N₀)).Perm (bumpOnce (initSeg y N₀)) := by
      rw [List.perm_iff_count]
      intro a
      have hx1 := count_bumpedWords_add_sum_rowCount 1 a (initSeg x N₀)
      have hy1 := count_bumpedWords_add_sum_rowCount 1 a (initSeg y N₀)
      simp only [bumpedWords_succ, bumpedWords_zero, Finset.range_one, Finset.sum_singleton,
        rowCount_def] at hx1 hy1
      rw [hrow0 N₀ le_rfl, hperm_N₀.count_eq a] at hx1
      omega
    have hbump_eq : ∀ j ≥ N₀,
        (TauCeti.rowBump (x j) ((rskP (initSeg x j)).headD [])).2 =
          (TauCeti.rowBump (y j) ((rskP (initSeg y j)).headD [])).2 := fun j hj ↦ by
      rw [← getD_zero_eq_headD', ← getD_zero_eq_headD', hrow0 j hj,
        wordTail_eq_iff.mp htail_N₀ j hj]
    have hblen_eq : ∀ j ≥ N₀,
        (bumpOnce (initSeg x j)).length = (bumpOnce (initSeg y j)).length := fun j hj ↦ by
      induction j, hj using Nat.le_induction with
      | base => exact hb_perm.length_eq
      | succ j hj ihj =>
        rw [initSeg_succ, initSeg_succ, bumpOnce_append_singleton, bumpOnce_append_singleton,
          List.length_append, List.length_append, ihj, hbump_eq j hj]
    set bx := infBumpSeq hk x
    set by_ := infBumpSeq hk y
    set n'' := (bumpOnce (initSeg x N₀)).length
    have hdef_b : deFinettiRel n'' bx by_ := by
      rw [deFinettiRel_iff]
      refine ⟨wordTail_eq_iff.mpr fun m hm ↦ ?_, ?_⟩
      · have hex_j : ∃ j, N₀ ≤ j ∧ (bumpOnce (initSeg x j)).length = m ∧
            (bumpOnce (initSeg x (j + 1))).length = m + 1 := by
          classical
          rcases exists_length_bumpOnce_eq hk hx (n := N₀) (M := m + 1) (by omega) with
            ⟨J, hN₀J, hlenJx⟩
          have hex1 : ∃ t, N₀ ≤ t ∧ m + 1 ≤ (bumpOnce (initSeg x t)).length :=
            ⟨J, hN₀J, by omega⟩
          have ht := Nat.find_spec hex1
          have ht_gt : N₀ < Nat.find hex1 := by
            by_contra hle
            have hEq : Nat.find hex1 = N₀ := by omega
            rw [hEq] at ht
            omega
          have hmin := Nat.find_min hex1 (show Nat.find hex1 - 1 < Nat.find hex1 by omega)
          have ht_prev : (bumpOnce (initSeg x (Nat.find hex1 - 1))).length < m + 1 := by omega
          have hsucc : Nat.find hex1 - 1 + 1 = Nat.find hex1 := by omega
          have hstep_t := bumpedWords_append_singleton_step 1
            (initSeg x (Nat.find hex1 - 1)) (x (Nat.find hex1 - 1))
          simp only [bumpedWords_succ, bumpedWords_zero, ← initSeg_succ, hsucc] at hstep_t
          rcases hstep_t with heq | ⟨b, hb⟩
          · rw [heq] at ht; omega
          · have hlen_t : (bumpOnce (initSeg x (Nat.find hex1))).length =
                (bumpOnce (initSeg x (Nat.find hex1 - 1))).length + 1 := by rw [hb]; simp
            exact ⟨Nat.find hex1 - 1, by omega, by omega, by rw [hsucc]; omega⟩
        rcases hex_j with ⟨j, hN₀j, hlen_j, hlen_j1⟩
        have hopt_ne : (TauCeti.rowBump (x j) ((rskP (initSeg x j)).headD [])).2 ≠ none := by
          intro hnone
          rw [initSeg_succ, bumpOnce_append_singleton, hnone, Option.toList_none,
            List.append_nil] at hlen_j1
          omega
        rcases Option.ne_none_iff_exists'.mp hopt_ne with ⟨b, hoptx⟩
        have hopty : (TauCeti.rowBump (y j) ((rskP (initSeg y j)).headD [])).2 = some b :=
          (hbump_eq j hN₀j).symm.trans hoptx
        apply Fin.succ_injective
        change Fin.succ (infBumpSeq hk x m) = Fin.succ (infBumpSeq hk y m)
        rw [succ_infBumpSeq_of_bump hk x hlen_j hoptx,
          succ_infBumpSeq_of_bump hk y ((hblen_eq j hN₀j).symm.trans hlen_j) hopty]
      · rw [List.perm_iff_count]
        intro a
        rw [← List.count_map_of_injective _ _ (Fin.succ_injective k),
          ← List.count_map_of_injective _ _ (Fin.succ_injective k)]
        conv_lhs => rw [show n'' = (bumpOnce (initSeg x N₀)).length from rfl]
        conv_rhs => rw [show n'' = (bumpOnce (initSeg y N₀)).length from hblen_eq N₀ le_rfl]
        rw [map_succ_initSeg_infBumpSeq, map_succ_initSeg_infBumpSeq]
        exact hb_perm.count_eq (Fin.succ a)
    rcases ih (infBumpSeq_mem_flushingSet hk hx) (infBumpSeq_mem_flushingSet hk hy) hdef_b with
      ⟨M, hM, hPb, _⟩
    rcases exists_length_bumpOnce_eq hk hx (n := N₀) (M := M) hM with ⟨N, hN₀N, hMx⟩
    have hMy : (bumpOnce (initSeg y N)).length = M := (hblen_eq N hN₀N).symm.trans hMx
    have htailP : (rskP (initSeg x N)).tail = (rskP (initSeg y N)).tail := by
      have h1 := congrArg (List.map (List.map Fin.succ)) hPb
      rw [← rskP_map_of_strictMono Fin.strictMono_succ (initSeg bx _),
        ← rskP_map_of_strictMono Fin.strictMono_succ (initSeg by_ _)] at h1
      conv_lhs at h1 => rw [← hMx]
      conv_rhs at h1 => rw [← hMy]
      rw [map_succ_initSeg_infBumpSeq, map_succ_initSeg_infBumpSeq, rskP_bumpOnce,
        rskP_bumpOnce] at h1
      exact h1
    refine ⟨N, le_trans hnN₀ hN₀N, rskP_eq_of_getD_zero_and_tail (hrow0 N hN₀N) htailP, ?_⟩
    exact wordTail_eq_iff.mpr fun j hj ↦ wordTail_eq_iff.mp htail_N₀ j (le_trans hN₀N hj)

/-- **Lemma 4 on `flushingSet k`** (Section 4.2): For `x, y ∈ flushingSet k`, if
`deFinettiRel n x y` then there exists `N ≥ n` such that `youngTailRel N x y`. -/
theorem lemma_definetti_on_flushingSet {k : ℕ} {x y : ℕ → Fin k}
    (hx : x ∈ flushingSet k) (hy : y ∈ flushingSet k) {n : ℕ}
    (h : deFinettiRel n x y) : ∃ N ≥ n, youngTailRel N x y := by
  rcases lemma_definetti_rskP_on_flushingSet hx hy h with ⟨N, hN, hP, hwt⟩
  exact ⟨N, hN, youngTailRel_of_rskP_eq_and_wordTail_eq hP hwt⟩

/-! ### Finite-permutation-invariant flushing set and almost-sure Lemma 4 -/

/-- Reindexing an infinite sequence `x : ℕ → α` by a finite permutation `σ : Equiv.Perm (Fin n)`
acting on the first `n` coordinates. -/
def finPermAction {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ℕ → α) : ℕ → α :=
  fun i ↦ if h : i < n then x (σ ⟨i, h⟩) else x i

lemma finPermAction_def {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ℕ → α) :
    finPermAction σ x = fun i ↦ if h : i < n then x (σ ⟨i, h⟩) else x i := by rfl

@[simp]
lemma finPermAction_apply {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ℕ → α) (i : ℕ) :
    finPermAction σ x i = if h : i < n then x (σ ⟨i, h⟩) else x i := by rfl

private def extendFinPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm ℕ where
  toFun i := if h : i < n then (σ ⟨i, h⟩).val else i
  invFun i := if h : i < n then (σ.symm ⟨i, h⟩).val else i
  left_inv i := by
    dsimp only
    split_ifs with h1 h2
    · exact congrArg Fin.val (σ.symm_apply_apply ⟨i, h1⟩)
    · exact absurd (σ ⟨i, h1⟩).isLt h2
    · rfl
  right_inv i := by
    dsimp only
    split_ifs with h1 h2
    · exact congrArg Fin.val (σ.apply_symm_apply ⟨i, h1⟩)
    · exact absurd (σ.symm ⟨i, h1⟩).isLt h2
    · rfl

private lemma measurable_finPermAction {k n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Measurable (finPermAction (α := Fin k) σ) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hEq : (fun x : ℕ → Fin k ↦ finPermAction σ x i) = fun x ↦ x (extendFinPerm σ i) := by
    funext x
    dsimp only [finPermAction, extendFinPerm, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  rw [hEq]
  exact measurable_pi_apply (extendFinPerm σ i)

private lemma measurePreserving_finPermAction {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (finPermAction (α := Fin k) σ) (bernoulliMeasure p) (bernoulliMeasure p) := by
  have hprob : IsProbabilityMeasure (bernoulliSingleMeasure p) :=
    isProbabilityMeasure_bernoulliSingleMeasure hp
  refine ⟨measurable_finPermAction σ, ?_⟩
  rw [bernoulliMeasure_def]
  set π := extendFinPerm σ
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ bernoulliSingleMeasure p) fun s t ht ↦ ?_
  have hpre : finPermAction (α := Fin k) σ ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi ((s.image π : Finset ℕ) : Set ℕ) (fun j ↦ t (π.symm j)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, finPermAction_apply]
    constructor
    · rintro hx j ⟨i, hi, rfl⟩
      have hxi : x (π i) ∈ t i := by
        have h := hx i hi
        dsimp only [π, extendFinPerm, Equiv.coe_fn_mk]
        split_ifs at h ⊢ <;> exact h
      simpa [π.symm_apply_apply] using hxi
    · intro hx i hi
      have h := hx (π i) ⟨i, hi, rfl⟩
      rw [π.symm_apply_apply] at h
      dsimp only [π, extendFinPerm, Equiv.coe_fn_mk] at h
      split_ifs at h ⊢ <;> exact h
  rw [Measure.map_apply (measurable_finPermAction σ)
      (MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ ht i),
    hpre,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ bernoulliSingleMeasure p) (fun j _ ↦ ht (π.symm j)),
    Finset.prod_image (fun a _ b _ h ↦ π.injective h)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [π.symm_apply_apply]

/-- The finite-permutation-invariant flushing set: all sequences `x : ℕ → Fin k` whose image under
every finite-prefix permutation lies in `flushingSet k`. -/
def permClosedFlushingSet (k : ℕ) : Set (ℕ → Fin k) :=
  {x | ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), finPermAction σ x ∈ flushingSet k}

@[simp]
lemma mem_permClosedFlushingSet_iff {k : ℕ} {x : ℕ → Fin k} :
    x ∈ permClosedFlushingSet k ↔
      ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), finPermAction σ x ∈ flushingSet k := Iff.rfl

/-- `permClosedFlushingSet k` is measurable. -/
theorem measurableSet_permClosedFlushingSet (k : ℕ) :
    MeasurableSet (permClosedFlushingSet k) := by
  have heq : permClosedFlushingSet k =
      ⋂ n : ℕ, ⋂ σ : Equiv.Perm (Fin n), finPermAction σ ⁻¹' flushingSet k := by
    ext x; simp [permClosedFlushingSet]
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun σ ↦
    (measurable_finPermAction σ) (measurableSet_flushingSet k)

/-- `permClosedFlushingSet k` has full Bernoulli measure. -/
theorem bernoulliMeasure_permClosedFlushingSet_compl {k : ℕ} {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) :
    bernoulliMeasure p (permClosedFlushingSet k)ᶜ = 0 := by
  have hcompl : (permClosedFlushingSet k)ᶜ =
      ⋃ n : ℕ, ⋃ σ : Equiv.Perm (Fin n), finPermAction σ ⁻¹' (flushingSet k)ᶜ := by
    ext x; simp [permClosedFlushingSet]
  rw [hcompl]
  refine measure_iUnion_null fun n ↦ measure_iUnion_null fun σ ↦ ?_
  rw [(measurePreserving_finPermAction hp σ).measure_preimage
    (measurableSet_flushingSet k).compl.nullMeasurableSet]
  exact bernoulliMeasure_flushingSet_compl hp

/-- Deterministic Lemma 4 on `permClosedFlushingSet k` (without requiring a separate
flushing hypothesis on `y`). -/
theorem lemma_definetti_on_permClosedFlushingSet {k : ℕ} {x : ℕ → Fin k}
    (hx : x ∈ permClosedFlushingSet k) {y : ℕ → Fin k} {n : ℕ}
    (h : deFinettiRel n x y) : ∃ N ≥ n, youngTailRel N x y := by
  have hxf : x ∈ flushingSet k := by
    have h1 := (mem_permClosedFlushingSet_iff.mp hx) 0 1
    have hid : finPermAction (1 : Equiv.Perm (Fin 0)) x = x := by
      funext i; simp [finPermAction]
    rwa [hid] at h1
  rcases exists_perm_of_deFinettiRel h with ⟨σ, hσ⟩
  have hy_eq : y = finPermAction σ x := by
    funext i
    dsimp only [finPermAction]
    split_ifs with hi
    · exact hσ ⟨i, hi⟩
    · exact (wordTail_eq_iff.mp ((deFinettiRel_iff n x y).mp h).1 i (le_of_not_gt hi)).symm
  have hyf : y ∈ flushingSet k := by
    rw [hy_eq]
    exact (mem_permClosedFlushingSet_iff.mp hx) n σ
  exact lemma_definetti_on_flushingSet hxf hyf h

/-- **Almost-sure Lemma 4** (Section 4.2): For `bernoulliMeasure p`-almost every `x`,
every sequence `y` equivalent to `x` under `deFinettiRel n` satisfies `youngTailRel N x y` for
some `N ≥ n`. -/
theorem ae_lemma_definetti {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) (n : ℕ) :
    ∀ᵐ x ∂bernoulliMeasure p, ∀ y, deFinettiRel n x y → ∃ N ≥ n, youngTailRel N x y := by
  have hae : ∀ᵐ x ∂bernoulliMeasure p, x ∈ permClosedFlushingSet k := by
    rw [ae_iff]
    simpa [Set.compl_def] using bernoulliMeasure_permClosedFlushingSet_compl hp
  filter_upwards [hae] with x hx y hy
  exact lemma_definetti_on_permClosedFlushingSet hx hy

end Papers.arxiv_2101_06080
