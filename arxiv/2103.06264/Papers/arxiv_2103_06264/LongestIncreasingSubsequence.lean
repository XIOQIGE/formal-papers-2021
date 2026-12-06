module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, "A Lattice Linear Predicate
   Parallel Algorithm for the Dynamic Programming Problems", arXiv:2103.06264,
   https://arxiv.org/abs/2103.06264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06264.Basic
public import Papers.arxiv_2103_06264.ParallelRW
public import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Section 3: Longest Increasing Subsequences via LLP

This module formalizes Section 3 (`sec:longest`, `main.tex:448–603`) of Vijay K. Garg,
*A Lattice Linear Predicate Parallel Algorithm for the Dynamic Programming Problems*
(`arXiv:2103.06264`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2103_06264.lisPre`: predecessors `pre(j) = {i < j | A[i] < A[j]}`
  (`main.tex:462`).
* `Papers.arxiv_2103_06264.IsIncIndexSubseqEnding`, `Papers.arxiv_2103_06264.lisEndLen`,
  `Papers.arxiv_2103_06264.lisGlobalLen`: exact lengths of longest strictly increasing
  subsequences ending at `j` and globally.
* `Papers.arxiv_2103_06264.lisPred`, `Papers.arxiv_2103_06264.lisEqPred`: the lattice-linear
  constraint `B` and stronger recurrence `B_*` (`main.tex:473–474, 487`).
* `Papers.arxiv_2103_06264.llpLISStep`, `Papers.arxiv_2103_06264.llpLISRun`: Algorithm 2
  (`LLP-Longest-Increasing-Subsequence`, `main.tex:499–508`).
* `Papers.arxiv_2103_06264.llp2LISStep`, `Papers.arxiv_2103_06264.LLP2AsyncStep`:
  Algorithm 3 (`LLP2-Longest-Increasing-Subsequence`, `main.tex:516–529`) in both synchronous
  and asynchronous read-write form.
* `Papers.arxiv_2103_06264.llp2LISCREWProgram`,
  `Papers.arxiv_2103_06264.llp2LISUniformCREWProgram`: concrete CREW read-write parallel
  executions achieving `O(Δ log n)` wave-stopping and uniform `n`-wave `O(n log n)` parallel
  time with `O(n^2)` processors.
* `Papers.arxiv_2103_06264.lisOddDirectPred`, `Papers.arxiv_2103_06264.lisOddDPPred`,
  `Papers.arxiv_2103_06264.lisGapDirectPred`, `Papers.arxiv_2103_06264.lisGapDPPred`:
  constrained LIS predicates (Lemma 4, `main.tex:554–571`).

## Main results

* `Papers.arxiv_2103_06264.isLatticeLinear_lisPred`: Lemma 2 (`main.tex:486–494`).
* `Papers.arxiv_2103_06264.isLeast_lisPred_lisEndLen`,
  `Papers.arxiv_2103_06264.lisEndLen_isGreatest`,
  `Papers.arxiv_2103_06264.exists_sortedLT_sublist_iff_le_lisGlobalLen`: exact combinatorial
  characterization of the least feasible vector.
* `Papers.arxiv_2103_06264.llp2LISRun_spec`, `Papers.arxiv_2103_06264.llp2Async_invariant`,
  `Papers.arxiv_2103_06264.exists_parallel_lis_rw_algorithm`,
  `Papers.arxiv_2103_06264.llp2LISCREWWave_iter_spec`,
  `Papers.arxiv_2103_06264.llp2LISUniformCREWProgram_spec`: Lemma 3 (`main.tex:549–551`).
* `Papers.arxiv_2103_06264.isLatticeLinear_lisOddDirectPred`,
  `Papers.arxiv_2103_06264.isLatticeLinear_lisOddDPPred`,
  `Papers.arxiv_2103_06264.lisOddEndLen_isGreatest`,
  `Papers.arxiv_2103_06264.isLatticeLinear_lisGapDirectPred`,
  `Papers.arxiv_2103_06264.isLatticeLinear_lisGapDPPred`,
  `Papers.arxiv_2103_06264.lisGapEndLen_isGreatest`: Lemma 4 (`main.tex:554–571`).
-/

public section

namespace Papers.arxiv_2103_06264

/-! ### Predecessor DAG and Combinatorial LIS Length -/

section LISCore

/-- Predecessor set `pre(j) = {i < j | A i < A j}` in the LIS DAG `H` (`main.tex:460–462`). -/
@[expose]
def lisPre {n : ℕ} (A : Fin n → ℤ) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => i < j ∧ A i < A j

/-- Membership characterization for `lisPre`. -/
theorem mem_lisPre_iff {n : ℕ} {A : Fin n → ℤ} {i j : Fin n} :
    i ∈ lisPre A j ↔ i < j ∧ A i < A j := by
  simp [lisPre]

/-- The LIS DAG is acyclic: every edge goes strictly forward in index (`main.tex:461`). -/
theorem lt_of_mem_lisPre {n : ℕ} {A : Fin n → ℤ} {i j : Fin n} (h : i ∈ lisPre A j) :
    i < j :=
  (mem_lisPre_iff.mp h).1

/-- A valid strictly increasing index subsequence of `A` ending at index `j`: a nonempty list of
indices that is strictly increasing in both position and value, with last element `j`. -/
@[expose]
def IsIncIndexSubseqEnding {n : ℕ} (A : Fin n → ℤ) (j : Fin n) (s : List (Fin n)) : Prop :=
  s ≠ [] ∧ s.Pairwise (fun i₁ i₂ => i₁ < i₂ ∧ A i₁ < A i₂) ∧ s.getLast? = some j

/-- Exact length of the longest strictly increasing subsequence of `A` ending at index `j`,
computed by well-founded recursion on `j.val` along the acyclic predecessor DAG. -/
def lisEndLen {n : ℕ} (A : Fin n → ℤ) : Fin n → ℕ
  | j =>
    max 1 ((lisPre A j).attach.sup fun ⟨i, hi⟩ =>
      have : i.val < j.val := lt_of_mem_lisPre hi
      lisEndLen A i + 1)
termination_by j => j.val

/-- Unfolding recurrence for `lisEndLen`:
`lisEndLen A j = max 1 (sup_{i ∈ pre(j)} (lisEndLen A i + 1))`. -/
theorem lisEndLen_eq {n : ℕ} (A : Fin n → ℤ) (j : Fin n) :
    lisEndLen A j = max 1 ((lisPre A j).sup fun i => lisEndLen A i + 1) := by
  rw [lisEndLen]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun x _ => Finset.le_sup (f := fun i => lisEndLen A i + 1) x.2
  · refine Finset.sup_le fun i hi =>
      Finset.le_sup (f := fun x : {i // i ∈ lisPre A j} => lisEndLen A x.1 + 1)
        (Finset.mem_attach _ ⟨i, hi⟩)

/-- Every index has `1 ≤ lisEndLen A j`. -/
theorem one_le_lisEndLen {n : ℕ} (A : Fin n → ℤ) (j : Fin n) : 1 ≤ lisEndLen A j := by
  rw [lisEndLen_eq]
  exact le_max_left _ _

/-- For every predecessor `i ∈ lisPre A j`, `lisEndLen A i + 1 ≤ lisEndLen A j`. -/
theorem lisEndLen_succ_le_of_mem_lisPre {n : ℕ} {A : Fin n → ℤ} {i j : Fin n}
    (h : i ∈ lisPre A j) : lisEndLen A i + 1 ≤ lisEndLen A j := by
  rw [lisEndLen_eq A j]
  exact le_trans (Finset.le_sup (f := fun k => lisEndLen A k + 1) h) (le_max_right 1 _)

/-- Upper bound: `lisEndLen A j ≤ j.val + 1`, and hence `≤ n`. -/
theorem lisEndLen_le_val_succ {n : ℕ} (A : Fin n → ℤ) (j : Fin n) :
    lisEndLen A j ≤ j.val + 1 := by
  induction hj : j.val using Nat.strong_induction_on generalizing j with
  | _ m ih =>
    rw [lisEndLen_eq]
    refine max_le (by omega) (Finset.sup_le fun i hi => ?_)
    have hilt : i.val < m := hj ▸ lt_of_mem_lisPre hi
    have hi_le := ih i.val hilt i rfl
    omega

/-- Upper bound: `lisEndLen A j ≤ n`. -/
theorem lisEndLen_le_n {n : ℕ} (A : Fin n → ℤ) (j : Fin n) : lisEndLen A j ≤ n :=
  le_trans (lisEndLen_le_val_succ A j) j.isLt

/-- Global length `Δ` of the longest strictly increasing subsequence of `A`
(`main.tex:204, 540`). -/
@[expose]
def lisGlobalLen {n : ℕ} (A : Fin n → ℤ) : ℕ :=
  Finset.univ.sup (lisEndLen A)

/-- `lisEndLen A j ≤ lisGlobalLen A` for every `j`. -/
theorem lisEndLen_le_lisGlobalLen {n : ℕ} (A : Fin n → ℤ) (j : Fin n) :
    lisEndLen A j ≤ lisGlobalLen A :=
  Finset.le_sup (f := lisEndLen A) (Finset.mem_univ j)

/-- `lisGlobalLen A ≤ n`. -/
theorem lisGlobalLen_le_n {n : ℕ} (A : Fin n → ℤ) : lisGlobalLen A ≤ n :=
  Finset.sup_le fun j _ => lisEndLen_le_n A j

private theorem eq_dropLast_append_singleton_of_getLast? {α : Type*} {s : List α} {j : α}
    (hsne : s ≠ []) (hslast : s.getLast? = some j) : ∃ init, s = init ++ [j] := by
  have hlast : s.getLast hsne = j := by
    rw [List.getLast?_eq_some_getLast hsne] at hslast
    exact Option.some.inj hslast
  exact ⟨s.dropLast, (List.dropLast_append_getLast hsne).symm.trans (by rw [hlast])⟩

/-- **Combinatorial exactness of `lisEndLen`**: `lisEndLen A j` is the greatest length among all
strictly increasing index subsequences of `A` ending at `j` (`main.tex:463–464`). -/
theorem lisEndLen_isGreatest {n : ℕ} (A : Fin n → ℤ) (j : Fin n) :
    IsGreatest {k | ∃ s, IsIncIndexSubseqEnding A j s ∧ s.length = k} (lisEndLen A j) := by
  constructor
  · induction hj : j.val using Nat.strong_induction_on generalizing j with
    | _ m ih =>
      rw [lisEndLen_eq]
      by_cases hpre : (lisPre A j).Nonempty
      · obtain ⟨i₀, hi₀, hsup⟩ :=
          Finset.exists_mem_eq_sup (lisPre A j) hpre (fun i => lisEndLen A i + 1)
        have hle1 : 1 ≤ lisEndLen A i₀ + 1 := Nat.succ_le_succ (Nat.zero_le _)
        rw [hsup, max_eq_right hle1]
        have hilt : i₀.val < m := hj ▸ lt_of_mem_lisPre hi₀
        obtain ⟨s, ⟨hsne, hspw, hslast⟩, hslen⟩ := ih i₀.val hilt i₀ rfl
        refine ⟨s ++ [j], ⟨by simp, ?_, by simp⟩, by simp [hslen]⟩
        rw [List.pairwise_append]
        refine ⟨hspw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
        rw [List.mem_singleton] at hy
        subst hy
        have hlt_ij := mem_lisPre_iff.mp hi₀
        have hx_le : x ≤ i₀ ∧ A x ≤ A i₀ := by
          obtain ⟨init, rfl⟩ := eq_dropLast_append_singleton_of_getLast? hsne hslast
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx_init | rfl
          · rw [List.pairwise_append] at hspw
            have hrel := hspw.2.2 x hx_init i₀ (List.mem_singleton_self i₀)
            exact ⟨le_of_lt hrel.1, le_of_lt hrel.2⟩
          · exact ⟨le_rfl, le_rfl⟩
        exact ⟨lt_of_le_of_lt hx_le.1 hlt_ij.1, lt_of_le_of_lt hx_le.2 hlt_ij.2⟩
      · have hempty : lisPre A j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpre
        rw [hempty, Finset.sup_empty, Nat.bot_eq_zero, max_eq_left (by omega)]
        exact ⟨[j], ⟨by simp, List.pairwise_singleton _ _, by simp⟩, rfl⟩
  · rintro k ⟨s, ⟨hsne, hspw, hslast⟩, rfl⟩
    obtain ⟨init, hs_eq⟩ := eq_dropLast_append_singleton_of_getLast? hsne hslast
    clear hsne hslast
    induction init using List.reverseRecOn generalizing j s with
    | nil =>
      rw [hs_eq]
      exact one_le_lisEndLen A j
    | append_singleton pref i₀ ih =>
      rw [hs_eq] at hspw
      have hpw_pref : (pref ++ [i₀]).Pairwise (fun i₁ i₂ => i₁ < i₂ ∧ A i₁ < A i₂) :=
        (List.pairwise_append.mp hspw).1
      have hrel : i₀ < j ∧ A i₀ < A j :=
        (List.pairwise_append.mp hspw).2.2 i₀ (by simp) j (List.mem_singleton_self j)
      have hlen_pref : (pref ++ [i₀]).length ≤ lisEndLen A i₀ :=
        ih i₀ (pref ++ [i₀]) hpw_pref rfl
      have hstep : lisEndLen A i₀ + 1 ≤ lisEndLen A j :=
        lisEndLen_succ_le_of_mem_lisPre (mem_lisPre_iff.mpr hrel)
      rw [hs_eq]
      simp only [List.length_append, List.length_singleton] at hlen_pref ⊢
      omega

/-- **Bridge to `List.Sublist` and `List.SortedLT`**: `List.ofFn A` has a strictly increasing
sublist of length `k` if and only if `k ≤ lisGlobalLen A`. -/
theorem exists_sortedLT_sublist_iff_le_lisGlobalLen {n : ℕ} (A : Fin n → ℤ) (k : ℕ) :
    (∃ t : List ℤ, t.Sublist (List.ofFn A) ∧ t.Pairwise (· < ·) ∧ t.length = k) ↔
      k ≤ lisGlobalLen A := by
  constructor
  · rintro ⟨t, hsub, hpw, rfl⟩
    cases ht : t with
    | nil => exact Nat.zero_le _
    | cons a rest =>
      subst ht
      -- Lift a sublist of `List.ofFn A` to a strictly increasing index list in `List.finRange n`.
      have hlift : ∀ (l : List (Fin n)) (u : List ℤ),
          u.Sublist (l.map A) → l.Pairwise (· < ·) → u.Pairwise (· < ·) →
          ∃ s : List (Fin n), s.Sublist l ∧ s.map A = u ∧
            s.Pairwise (fun i₁ i₂ => i₁ < i₂ ∧ A i₁ < A i₂) := by
        intro l
        induction l with
        | nil =>
          intro u hu _ _
          cases hu
          exact ⟨[], List.Sublist.slnil, rfl, List.Pairwise.nil⟩
        | cons x xs ih =>
          intro u hu hlpw hupw
          rw [List.map_cons] at hu
          cases hu with
          | cons _ hu' =>
            obtain ⟨s, hs_sub, hs_map, hs_pw⟩ := ih u hu' (List.Pairwise.of_cons hlpw) hupw
            exact ⟨s, List.Sublist.cons x hs_sub, hs_map, hs_pw⟩
          | cons_cons _ hu' =>
            rename_i u'
            obtain ⟨s, hs_sub, hs_map, hs_pw⟩ :=
              ih u' hu' (List.Pairwise.of_cons hlpw) (List.Pairwise.of_cons hupw)
            refine ⟨x :: s, List.Sublist.cons_cons x hs_sub, by simp [hs_map], ?_⟩
            rw [List.pairwise_cons]
            refine ⟨fun y hy => ?_, hs_pw⟩
            have hy_xs : y ∈ xs := hs_sub.subset hy
            have hx_lt_y : x < y := (List.pairwise_cons.mp hlpw).1 y hy_xs
            have hAx_lt_Ay : A x < A y := by
              have hmem : A y ∈ u' := hs_map ▸ List.mem_map_of_mem hy
              exact (List.pairwise_cons.mp hupw).1 (A y) hmem
            exact ⟨hx_lt_y, hAx_lt_Ay⟩
      have hofFn : List.ofFn A = (List.finRange n).map A := by
        apply List.ext_getElem <;> simp
      rw [hofFn] at hsub
      have hfr_pw : (List.finRange n).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp [Fin.lt_def, hij]
      obtain ⟨s, _, hs_map, hs_pw⟩ := hlift (List.finRange n) (a :: rest) hsub hfr_pw hpw
      have hsne : s ≠ [] := by
        intro hnil
        rw [hnil] at hs_map
        cases hs_map
      let j := s.getLast hsne
      have his : IsIncIndexSubseqEnding A j s :=
        ⟨hsne, hs_pw, List.getLast?_eq_some_getLast hsne⟩
      have hle_j : s.length ≤ lisEndLen A j :=
        (lisEndLen_isGreatest A j).2 ⟨s, his, rfl⟩
      have hlen_eq : (a :: rest).length = s.length := by rw [← hs_map, List.length_map]
      rw [hlen_eq]
      exact le_trans hle_j (lisEndLen_le_lisGlobalLen A j)
  · intro hk
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨[], List.nil_sublist _, List.Pairwise.nil, rfl⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
        by_contra hemp
        have hempty : (Finset.univ : Finset (Fin n)) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hemp
        have h0 : lisGlobalLen A = 0 := by simp [lisGlobalLen, hempty]
        omega
      obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hne (lisEndLen A)
      obtain ⟨s, ⟨_, hspw, _⟩, hslen⟩ := (lisEndLen_isGreatest A j).1
      have hsub_fr : s.Sublist (List.finRange n) := by
        have hinc : s.Pairwise (· < ·) := hspw.imp fun h => h.1
        have hsub_gen : ∀ (l : List (Fin n)) (m : ℕ),
            l.Pairwise (· < ·) → (∀ x ∈ l, x.val < m) →
            l.Sublist ((List.finRange n).take m) := by
          intro l m
          induction m generalizing l with
          | zero =>
            intro _ hlt
            cases l with
            | nil => simp
            | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
          | succ m ih =>
            intro hlpw hlt
            by_cases hmn : m < n
            · have htake : (List.finRange n).take (m + 1) =
                  (List.finRange n).take m ++ [⟨m, hmn⟩] := by
                rw [List.take_add_one]
                have hget : (List.finRange n)[m]? = some ⟨m, hmn⟩ := by
                  simp [hmn]
                rw [hget]
                simp
              rw [htake]
              cases l using List.reverseRecOn with
              | nil => exact List.nil_sublist _
              | append_singleton pref last =>
                have hlast_le : last.val ≤ m := Nat.lt_succ_iff.mp (hlt last (by simp))
                by_cases hlast_eq : last.val = m
                · have hlast_fin : last = ⟨m, hmn⟩ := Fin.ext hlast_eq
                  rw [hlast_fin]
                  have hpref_pw : pref.Pairwise (· < ·) :=
                    (List.pairwise_append.mp hlpw).1
                  have hpref_lt : ∀ x ∈ pref, x.val < m := fun x hx => by
                    have hrel := (List.pairwise_append.mp hlpw).2.2 x hx last (by simp)
                    exact hlast_eq ▸ hrel
                  exact List.Sublist.append (ih pref hpref_pw hpref_lt) (List.Sublist.refl _)
                · have hall_lt : ∀ x ∈ pref ++ [last], x.val < m := fun x hx => by
                    rw [List.mem_append, List.mem_singleton] at hx
                    rcases hx with hx | rfl
                    · have hrel := (List.pairwise_append.mp hlpw).2.2 x hx last (by simp)
                      have : x.val < last.val := hrel
                      omega
                    · omega
                  exact (ih (pref ++ [last]) hlpw hall_lt).trans (List.sublist_append_left _ _)
            · have hall_lt : ∀ x ∈ l, x.val < m := fun x _ => by
                have := x.isLt; omega
              have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m := by
                rw [List.take_of_length_le (by simp; omega),
                  List.take_of_length_le (by simp; omega)]
              rw [htake]
              exact ih l hlpw hall_lt
        have h := hsub_gen s n hinc (fun x _ => x.isLt)
        rw [List.take_of_length_le (by simp)] at h
        exact h
      have hofFn : List.ofFn A = (List.finRange n).map A := by
        apply List.ext_getElem <;> simp
      have htake_sub : ((s.take k).map A).Sublist (List.ofFn A) := by
        rw [hofFn]
        exact List.Sublist.map A ((List.take_sublist k s).trans hsub_fr)
      have htake_pw : ((s.take k).map A).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact (hspw.sublist (List.take_sublist k s)).imp fun h => h.2
      have htake_len : ((s.take k).map A).length = k := by
        rw [List.length_map, List.length_take, hslen]
        exact Nat.min_eq_left (by rw [← hj_eq]; exact hk)
      exact ⟨(s.take k).map A, htake_sub, htake_pw, htake_len⟩

end LISCore

/-! ### Lemma 2 & Algorithm 2 (`main.tex:472–508`) -/

section LISLemma2

/-- The LIS lattice-linear predicate `B` (`main.tex:473, 487`):
`G j ≥ 1` and `G j ≥ max {G i + 1 | i ∈ pre(j)}` for all `j`. -/
@[expose]
def lisPred {n : ℕ} (A : Fin n → ℤ) (G : Fin n → ℕ) : Prop :=
  (∀ j, 1 ≤ G j) ∧ (∀ j, (lisPre A j).sup (fun i => G i + 1) ≤ G j)

/-- The stronger equality predicate `B_*` (`main.tex:474`):
`G j = max 1 (sup_{i ∈ pre(j)} (G i + 1))` for all `j`. -/
@[expose]
def lisEqPred {n : ℕ} (A : Fin n → ℤ) (G : Fin n → ℕ) : Prop :=
  ∀ j, G j = max 1 ((lisPre A j).sup fun i => G i + 1)

/-- **Lemma 2 (`main.tex:486–494`)**: the LIS constraint `lisPred A` is lattice-linear on any
bounded vector lattice `boxLattice T`. -/
theorem isLatticeLinear_lisPred {n : ℕ} (A : Fin n → ℤ) (T : Fin n → ℕ) :
    IsLatticeLinear (boxLattice T) (lisPred A) := by
  refine isLatticeLinear_and ?_ ?_
  · exact isLatticeLinear_iAll fun j => isLatticeLinear_const_le (boxLattice T) j 1
  · refine isLatticeLinear_iAll fun j => ?_
    refine isLatticeLinear_ge_monotone (f := fun G => (lisPre A j).sup fun i => G i + 1) ?_ j
    intro G₁ _ G₂ _ hle
    exact Finset.sup_mono_fun fun i _ => Nat.add_le_add_right (hle i) 1

/-- `lisEndLen A` satisfies the stronger equality predicate `B_*` (`main.tex:474–475`). -/
theorem lisEqPred_lisEndLen {n : ℕ} (A : Fin n → ℤ) : lisEqPred A (lisEndLen A) :=
  lisEndLen_eq A

/-- `lisEndLen A` is the unique least feasible vector for `lisPred A` in `boxLattice T` whenever
`T` dominates `lisEndLen A` (in particular whenever `∀ j, n ≤ T j`) (`main.tex:477, 496`). -/
theorem isLeast_lisPred_lisEndLen {n : ℕ} (A : Fin n → ℤ) {T : Fin n → ℕ}
    (hT : ∀ j, lisEndLen A j ≤ T j) :
    IsLeast {H ∈ boxLattice T | lisPred A H} (lisEndLen A) := by
  refine ⟨⟨⟨fun _ => Nat.zero_le _, hT⟩, ⟨one_le_lisEndLen A, fun j => ?_⟩⟩, ?_⟩
  · rw [lisEndLen_eq]
    exact le_max_right _ _
  · rintro H ⟨_, hH1, hHpre⟩ j
    induction hj : j.val using Nat.strong_induction_on generalizing j with
    | _ m ih =>
      rw [lisEndLen_eq]
      refine max_le (hH1 j) (le_trans (Finset.sup_le fun i hi => ?_) (hHpre j))
      have hilt : i.val < m := hj ▸ lt_of_mem_lisPre hi
      have hi_le : lisEndLen A i ≤ H i := ih i.val hilt i rfl
      exact le_trans (Nat.add_le_add_right hi_le 1)
        (Finset.le_sup (f := fun k => H k + 1) hi)

/-- One synchronous iteration of Algorithm 2 (`LLP-Longest-Increasing-Subsequence`,
`main.tex:499–508`): advance each `G j` to `max (G j) (sup_{i ∈ pre(j)} (G i + 1))`. -/
@[expose]
def llpLISStep {n : ℕ} (A : Fin n → ℤ) (G : Fin n → ℕ) : Fin n → ℕ :=
  fun j => max (G j) ((lisPre A j).sup fun i => G i + 1)

/-- `r` synchronous rounds of Algorithm 2 starting from `G₀ = fun _ => 1` (`main.tex:504–506`). -/
@[expose]
def llpLISRun {n : ℕ} (A : Fin n → ℤ) : ℕ → Fin n → ℕ
  | 0 => fun _ => 1
  | r + 1 => llpLISStep A (llpLISRun A r)

/-- Algorithm 2 invariant and convergence: after `r` rounds,
`llpLISRun A r j = min (r + 1) (lisEndLen A j)`, so Algorithm 2 computes `lisEndLen A` exactly
within `lisGlobalLen A` rounds (`main.tex:510–511`). -/
theorem llpLISRun_eq_min {n : ℕ} (A : Fin n → ℤ) (r : ℕ) (j : Fin n) :
    llpLISRun A r j = min (r + 1) (lisEndLen A j) := by
  induction r generalizing j with
  | zero =>
    simp only [llpLISRun]
    exact (min_eq_left (one_le_lisEndLen A j)).symm
  | succ r ih =>
    simp only [llpLISRun, llpLISStep]
    rw [ih j]
    have hsup : (lisPre A j).sup (fun i => llpLISRun A r i + 1) =
        (lisPre A j).sup (fun i => min (r + 2) (lisEndLen A i + 1)) := by
      refine Finset.sup_congr rfl fun i _ => ?_
      rw [ih i]
      omega
    rw [hsup]
    have hsup_le : (lisPre A j).sup (fun i => min (r + 2) (lisEndLen A i + 1)) ≤
        min (r + 2) (lisEndLen A j) := by
      refine Finset.sup_le fun i hi => le_min (min_le_left _ _) ?_
      exact le_trans (min_le_right _ _) (lisEndLen_succ_le_of_mem_lisPre hi)
    refine le_antisymm (max_le (le_min (by omega) (min_le_right _ _)) hsup_le) ?_
    rw [lisEndLen_eq]
    by_cases hpre : (lisPre A j).Nonempty
    · obtain ⟨i₀, hi₀, heq⟩ :=
        Finset.exists_mem_eq_sup (lisPre A j) hpre (fun i => lisEndLen A i + 1)
      have h1 : 1 ≤ lisEndLen A i₀ + 1 := Nat.succ_le_succ (Nat.zero_le _)
      rw [heq, max_eq_right h1]
      exact le_trans (Finset.le_sup (f := fun i => min (r + 2) (lisEndLen A i + 1)) hi₀)
        (le_max_right _ _)
    · have hempty : lisPre A j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpre
      rw [hempty, Finset.sup_empty, Nat.bot_eq_zero]
      omega

/-- Exact convergence of Algorithm 2 after `lisGlobalLen A` steps (`main.tex:500–511`). -/
theorem llpLISRun_converges {n : ℕ} (A : Fin n → ℤ) :
    llpLISRun A (lisGlobalLen A) = lisEndLen A := by
  ext j
  rw [llpLISRun_eq_min]
  have hle := lisEndLen_le_lisGlobalLen A j
  omega

/-- Concrete benchmark from the paper (`main.tex:453–456`): on `A = [35, 38, 27, 45, 32]`,
`lisEndLen A = [1, 2, 1, 3, 2]`. -/
theorem lisEndLen_paper_example :
    let A : Fin 5 → ℤ := fun i =>
      match i.val with
      | 0 => 35 | 1 => 38 | 2 => 27 | 3 => 45 | _ => 32
    (lisEndLen A 0, lisEndLen A 1, lisEndLen A 2, lisEndLen A 3, lisEndLen A 4) =
      (1, 2, 1, 3, 2) := by
  intro A
  have h0 : lisEndLen A 0 = 1 := by
    rw [lisEndLen_eq]
    have hempty : lisPre A 0 = ∅ := by decide
    rw [hempty]; simp
  have h1 : lisEndLen A 1 = 2 := by
    rw [lisEndLen_eq]
    have hpre : lisPre A 1 = {0} := by decide
    rw [hpre, Finset.sup_singleton, h0]; rfl
  have h2 : lisEndLen A 2 = 1 := by
    rw [lisEndLen_eq]
    have hempty : lisPre A 2 = ∅ := by decide
    rw [hempty]; simp
  have h3 : lisEndLen A 3 = 3 := by
    rw [lisEndLen_eq]
    have hpre : lisPre A 3 = {0, 1, 2} := by decide
    rw [hpre, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton, h0, h1, h2]; rfl
  have h4 : lisEndLen A 4 = 2 := by
    rw [lisEndLen_eq]
    have hpre : lisPre A 4 = {2} := by decide
    rw [hpre, Finset.sup_singleton, h2]; rfl
  simp [h0, h1, h2, h3, h4]

end LISLemma2

/-! ### Algorithm 3 (`LLP2-LIS`), Asynchronous Read-Write Safety & Lemma 3 (`main.tex:516–551`) -/

section LISLemma3

/-- State of Algorithm 3 (`LLP2-Longest-Increasing-Subsequence`, `main.tex:516–529`). -/
@[ext]
structure LLP2LISState (n : ℕ) where
  /-- Current candidate lengths `G[j]`. -/
  val : Fin n → ℕ
  /-- Whether thread `j` has finalized `G[j]`. -/
  fixed : Fin n → Bool

/-- Initial state of Algorithm 3 (`main.tex:522`): `G[j] = 1` and `fixed[j] = false`. -/
@[expose]
def llp2LISInit (n : ℕ) : LLP2LISState n where
  val _ := 1
  fixed _ := false

/-- Forbidden condition of Algorithm 3 (`main.tex:525`):
`¬ fixed[j] ∧ ∀ i ∈ pre(j), fixed[i]`. -/
@[expose]
def llp2LISForbidden {n : ℕ} (A : Fin n → ℤ) (fixed : Fin n → Bool) (j : Fin n) : Prop :=
  fixed j = false ∧ ∀ i ∈ lisPre A j, fixed i = true

/-- One synchronous wave of Algorithm 3 (`main.tex:525–527`): every forbidden index `j` updates
`G[j]` to `max 1 (sup_{i ∈ pre(j)} (G[i] + 1))` and sets `fixed[j] := true`. -/
noncomputable def llp2LISStep {n : ℕ} (A : Fin n → ℤ) (st : LLP2LISState n) : LLP2LISState n := by
  classical
  exact
    { val := fun j =>
        if llp2LISForbidden A st.fixed j then
          max 1 ((lisPre A j).sup fun i => st.val i + 1)
        else st.val j
      fixed := fun j =>
        if llp2LISForbidden A st.fixed j then true else st.fixed j }

/-- `r` synchronous waves of Algorithm 3 from `llp2LISInit n`. -/
noncomputable def llp2LISRun {n : ℕ} (A : Fin n → ℤ) : ℕ → LLP2LISState n
  | 0 => llp2LISInit n
  | r + 1 => llp2LISStep A (llp2LISRun A r)

/-- Exact wave characterization of Algorithm 3 (`main.tex:531–541`): after `r` waves,
`fixed[j] = true ↔ lisEndLen A j ≤ r`, and every fixed index holds `val[j] = lisEndLen A j`.
Moreover, once fixed, `val[j]` is never updated again (at-most-once update property). -/
theorem llp2LISRun_spec {n : ℕ} (A : Fin n → ℤ) (r : ℕ) (j : Fin n) :
    ((llp2LISRun A r).fixed j = true ↔ lisEndLen A j ≤ r) ∧
    ((llp2LISRun A r).fixed j = true → (llp2LISRun A r).val j = lisEndLen A j) := by
  classical
  induction r generalizing j with
  | zero =>
    have h1 := one_le_lisEndLen A j
    simp only [llp2LISRun, llp2LISInit]
    exact ⟨⟨(fun h => by cases h), (fun h => by omega)⟩, (fun h => by cases h)⟩
  | succ r ih =>
    have hforb_iff : llp2LISForbidden A (llp2LISRun A r).fixed j ↔ lisEndLen A j = r + 1 := by
      constructor
      · rintro ⟨hfalse, hpre⟩
        have hgt : r < lisEndLen A j := by
          by_contra hle
          have ht : (llp2LISRun A r).fixed j = true := (ih j).1.mpr (not_lt.mp hle)
          rw [hfalse] at ht
          cases ht
        have hle : lisEndLen A j ≤ r + 1 := by
          rw [lisEndLen_eq]
          refine max_le (by omega) (Finset.sup_le fun i hi => ?_)
          have hi_le : lisEndLen A i ≤ r := (ih i).1.mp (hpre i hi)
          omega
        omega
      · intro heq
        refine ⟨?_, fun i hi => ?_⟩
        · cases h : (llp2LISRun A r).fixed j with
          | false => rfl
          | true =>
            have hle := (ih j).1.mp h
            omega
        · refine (ih i).1.mpr ?_
          have hsucc := lisEndLen_succ_le_of_mem_lisPre hi
          omega
    simp only [llp2LISRun, llp2LISStep]
    by_cases hf : llp2LISForbidden A (llp2LISRun A r).fixed j
    · have hlen : lisEndLen A j = r + 1 := hforb_iff.mp hf
      simp only [ite_eq_left hf]
      refine ⟨⟨fun _ => by omega, fun _ => trivial⟩, fun _ => ?_⟩
      rw [lisEndLen_eq]
      congr 1
      refine Finset.sup_congr rfl fun i hi => ?_
      rw [(ih i).2 (hf.2 i hi)]
    · simp only [ite_eq_right hf]
      have hne : lisEndLen A j ≠ r + 1 := fun heq => hf (hforb_iff.mpr heq)
      constructor
      · rw [(ih j).1]
        omega
      · exact (ih j).2

/-- Algorithm 3 updates each `val j` at most once: once `fixed j = true`, `llp2LISStep` leaves
`val j` and `fixed j` unchanged (`main.tex:513–514`). -/
theorem llp2LISStep_stable_of_fixed {n : ℕ} (A : Fin n → ℤ) (st : LLP2LISState n) (j : Fin n)
    (hfix : st.fixed j = true) :
    (llp2LISStep A st).val j = st.val j ∧ (llp2LISStep A st).fixed j = true := by
  classical
  have hnot : ¬ llp2LISForbidden A st.fixed j := fun h => by
    have h1 := h.1
    rw [hfix] at h1
    cases h1
  simp only [llp2LISStep, ite_eq_right hnot, hfix, and_self]

/-- **Asynchronous read-write execution of Algorithm 3 (`main.tex:543–546`)**: each thread `j`
maintains atomic single-writer registers `(val[j], fixed[j])` plus a local `computed[j]` flag
recording that `G[j]` has been written before `fixed[j] := true`. Under arbitrary interleavings
of reads (including stale reads of `fixed[i] = false`), whenever `fixed[j] = true` we have
`val[j] = lisEndLen A j`. -/
inductive LLP2AsyncStep {n : ℕ} (A : Fin n → ℤ) :
    (LLP2LISState n × (Fin n → Bool)) → (LLP2LISState n × (Fin n → Bool)) → Prop
  | writeVal (st : LLP2LISState n) (comp : Fin n → Bool) (j : Fin n)
      (hnotfix : st.fixed j = false)
      (hnotcomp : comp j = false)
      (hpre : ∀ i ∈ lisPre A j, st.fixed i = true) :
      LLP2AsyncStep A (st, comp)
        ({ val := Function.update st.val j (max 1 ((lisPre A j).sup fun i => st.val i + 1))
           fixed := st.fixed },
         Function.update comp j true)
  | writeFixed (st : LLP2LISState n) (comp : Fin n → Bool) (j : Fin n)
      (hcomp : comp j = true) :
      LLP2AsyncStep A (st, comp)
        ({ val := st.val, fixed := Function.update st.fixed j true }, comp)

/-- Asynchronous read-write safety invariant of Algorithm 3 (`main.tex:543–546`): across any
interleaving of `writeVal` and `writeFixed` steps from initialization, every computed or fixed
index holds the exact optimal length `lisEndLen A j`, and `val j` is written at most once. -/
theorem llp2Async_invariant {n : ℕ} (A : Fin n → ℤ) (s : LLP2LISState n × (Fin n → Bool))
    (hreach : Relation.ReflTransGen (LLP2AsyncStep A) (llp2LISInit n, fun _ => false) s) :
    (∀ j, s.2 j = true → s.1.val j = lisEndLen A j) ∧
    (∀ j, s.1.fixed j = true → s.2 j = true) := by
  induction hreach with
  | refl =>
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | @tail s₁ s₂ _ hstep ih =>
    cases hstep with
    | writeVal st comp j hnotfix hnotcomp hpre =>
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · by_cases hkj : k = j
        · subst hkj
          simp only [Function.update_self]
          rw [lisEndLen_eq]
          congr 1
          refine Finset.sup_congr rfl fun i hi => ?_
          rw [ih.1 i (ih.2 i (hpre i hi))]
        · simp only [Function.update_of_ne hkj] at hk ⊢
          exact ih.1 k hk
      · by_cases hkj : k = j
        · subst hkj; simp
        · simp only [Function.update_of_ne hkj]
          exact ih.2 k hk
    | writeFixed st comp j hcomp =>
      refine ⟨ih.1, fun k hk => ?_⟩
      by_cases hkj : k = j
      · subst hkj; exact hcomp
      · simp only [Function.update_of_ne hkj] at hk
        exact ih.2 k hk

/-- Shared-memory register address space for the CREW read-write parallel LIS algorithm:
`gReg j` holds `(false, G[j])`, `fixedReg j` holds `(fixed[j], 0)`, and `scratch j t` holds
the `(allFixed, maxPredPlus1)` reduction tree nodes for thread `j`. -/
inductive LISAddr (n d : ℕ)
  | gReg (j : Fin n)
  | fixedReg (j : Fin n)
  | scratch (j : Fin n) (t : Fin (2 ^ d))
  deriving DecidableEq

/-- Value stored in each atomic read-write register of the CREW LIS machine. -/
abbrev LISVal : Type := Bool × ℕ

/-- Associative, commutative monoid operation combining `(allFixed, maxVal)` pairs in the LIS
parallel binary-tree reduction. -/
@[expose]
def lisReduceOp (x y : LISVal) : LISVal :=
  (x.1 && y.1, max x.2 y.2)

/-- Step 1 of one CREW LIS wave: each processor `(j, t)` reads `fixedReg t` and `gReg t` (for
`t < n`) and writes the reduction leaf into `scratch j t`. -/
@[expose]
def lisLoadStep {n : ℕ} (A : Fin n → ℤ) (d : ℕ) :
    CREWStep (Fin n × Fin (2 ^ d)) (LISAddr n d) LISVal where
  read1 p :=
    if h : p.2.val < n then LISAddr.fixedReg ⟨p.2.val, h⟩ else LISAddr.fixedReg p.1
  read2 p :=
    if h : p.2.val < n then LISAddr.gReg ⟨p.2.val, h⟩ else LISAddr.gReg p.1
  writeAddr p _ _ := some (LISAddr.scratch p.1 p.2)
  writeVal p v1 v2 :=
    if h : p.2.val < n then
      let i : Fin n := ⟨p.2.val, h⟩
      if i ∈ lisPre A p.1 then (v1.1, v2.2 + 1) else (true, 0)
    else (true, 0)

/-- Step 3 of one CREW LIS wave: processor `(j, 0)` reads `fixedReg j` and reduction root
`scratch j 0`; if `¬ fixed[j]` and all predecessors are fixed, it writes `gReg j`. -/
@[expose]
def lisWriteGStep (n d : ℕ) :
    CREWStep (Fin n × Fin (2 ^ d)) (LISAddr n d) LISVal where
  read1 p := LISAddr.fixedReg p.1
  read2 p := LISAddr.scratch p.1 ⟨0, Nat.two_pow_pos d⟩
  writeAddr p v1 v2 :=
    if p.2.val = 0 ∧ v1.1 = false ∧ v2.1 = true then some (LISAddr.gReg p.1) else none
  writeVal _ _ v2 := (false, max 1 v2.2)

/-- Step 4 of one CREW LIS wave: processor `(j, 0)` reads `fixedReg j` and reduction root
`scratch j 0`; if `¬ fixed[j]` and all predecessors are fixed, it writes `fixedReg j := true`. -/
@[expose]
def lisWriteFixedStep (n d : ℕ) :
    CREWStep (Fin n × Fin (2 ^ d)) (LISAddr n d) LISVal where
  read1 p := LISAddr.fixedReg p.1
  read2 p := LISAddr.scratch p.1 ⟨0, Nat.two_pow_pos d⟩
  writeAddr p v1 v2 :=
    if p.2.val = 0 ∧ v1.1 = false ∧ v2.1 = true then some (LISAddr.fixedReg p.1) else none
  writeVal _ _ _ := (true, 0)

/-- One full CREW wave of `LLP2-LIS` (`Nat.clog 2 n + 3` parallel read-write steps). -/
@[expose]
def lisCREWWave {n : ℕ} (A : Fin n → ℤ) (d : ℕ) :
    List (CREWStep (Fin n × Fin (2 ^ d)) (LISAddr n d) LISVal) :=
  lisLoadStep A d ::
    batchedReduceSteps d LISAddr.scratch lisReduceOp ++
    [lisWriteGStep n d, lisWriteFixedStep n d]

/-- Complete `Δ`-wave CREW read-write parallel program for LIS (`Δ = lisGlobalLen A`,
`d = Nat.clog 2 n`). -/
@[expose]
def llp2LISCREWProgram {n : ℕ} (A : Fin n → ℤ) :
    CREWProgram (Fin n × Fin (2 ^ Nat.clog 2 n)) (LISAddr n (Nat.clog 2 n)) LISVal where
  steps := (List.replicate (lisGlobalLen A) (lisCREWWave A (Nat.clog 2 n))).flatten

/-- Initial memory for `llp2LISCREWProgram`: `G[j] = 1`, `fixed[j] = false`. -/
@[expose]
def lisInitMem (n d : ℕ) : LISAddr n d → LISVal
  | LISAddr.gReg _ => (false, 1)
  | LISAddr.fixedReg _ => (false, 0)
  | LISAddr.scratch _ _ => (true, 0)

private theorem lisReduceOp_assoc (a b c : LISVal) :
    lisReduceOp (lisReduceOp a b) c = lisReduceOp a (lisReduceOp b c) := by
  ext <;> simp [lisReduceOp, Bool.and_assoc, Nat.max_assoc]

private theorem lisReduceOp_comm (a b : LISVal) : lisReduceOp a b = lisReduceOp b a := by
  ext <;> simp [lisReduceOp, Bool.and_comm, Nat.max_comm]

private theorem lisReduceOp_lid (a : LISVal) : lisReduceOp (true, 0) a = a := by
  ext <;> simp [lisReduceOp]

private theorem lisReduceOp_rid (a : LISVal) : lisReduceOp a (true, 0) = a := by
  ext <;> simp [lisReduceOp]

private theorem finFold_lisReduceOp_fst {m : ℕ} (f : Fin m → LISVal) :
    (finFold lisReduceOp (true, 0) f).1 = finFold (· && ·) true (fun i => (f i).1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finFold_succ, lisReduceOp, ih (fun i => f i.castSucc)]

private theorem finFold_lisReduceOp_snd {m : ℕ} (f : Fin m → LISVal) :
    (finFold lisReduceOp (true, 0) f).2 = finFold max 0 (fun i => (f i).2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finFold_succ, lisReduceOp, ih (fun i => f i.castSucc)]

private theorem lisCREWWave_spec {n : ℕ} (A : Fin n → ℤ) (d : ℕ) (hd : n ≤ 2 ^ d)
    (st : LLP2LISState n) (mem : LISAddr n d → LISVal)
    (hg : ∀ j, mem (LISAddr.gReg j) = (false, st.val j))
    (hfix : ∀ j, mem (LISAddr.fixedReg j) = (st.fixed j, 0)) :
    ValidCREWExecution (lisCREWWave A d) mem ∧
    (∀ j, execSteps (lisCREWWave A d) mem (LISAddr.gReg j) =
      (false, (llp2LISStep A st).val j)) ∧
    (∀ j, execSteps (lisCREWWave A d) mem (LISAddr.fixedReg j) =
      ((llp2LISStep A st).fixed j, 0)) := by
  classical
  let sLoad := lisLoadStep A d
  let sRed := batchedReduceSteps d (LISAddr.scratch (n := n) (d := d)) lisReduceOp
  let sWG := lisWriteGStep n d
  let sWF := lisWriteFixedStep n d
  have hload_ex : sLoad.ExclusiveWrites mem := by
    intro p₁ p₂ a h₁ h₂
    simp only [sLoad, lisLoadStep] at h₁ h₂
    injection h₁ with ha₁
    injection h₂ with ha₂
    have heq : LISAddr.scratch p₁.1 p₁.2 = LISAddr.scratch p₂.1 p₂.2 := ha₁.trans ha₂.symm
    injection heq with h1 h2
    exact Prod.ext h1 h2
  let mem₁ := sLoad.exec mem
  have hmem₁_g : ∀ j, mem₁ (LISAddr.gReg j) = (false, st.val j) := by
    intro j
    rw [show mem₁ (LISAddr.gReg j) = mem (LISAddr.gReg j) from
      sLoad.exec_no_write fun p hp => by simp [sLoad, lisLoadStep] at hp]
    exact hg j
  have hmem₁_fix : ∀ j, mem₁ (LISAddr.fixedReg j) = (st.fixed j, 0) := by
    intro j
    rw [show mem₁ (LISAddr.fixedReg j) = mem (LISAddr.fixedReg j) from
      sLoad.exec_no_write fun p hp => by simp [sLoad, lisLoadStep] at hp]
    exact hfix j
  have hmem₁_sc : ∀ j (t : Fin (2 ^ d)),
      mem₁ (LISAddr.scratch j t) =
        if h : t.val < n then
          if (⟨t.val, h⟩ : Fin n) ∈ lisPre A j then
            (st.fixed ⟨t.val, h⟩, st.val ⟨t.val, h⟩ + 1)
          else (true, 0)
        else (true, 0) := by
    intro j t
    have hw : sLoad.writeAddr (j, t) (mem (sLoad.read1 (j, t))) (mem (sLoad.read2 (j, t))) =
        some (LISAddr.scratch j t) := rfl
    dsimp only [mem₁]
    rw [sLoad.exec_write hload_ex hw]
    simp only [sLoad, lisLoadStep]
    split_ifs with h hmem
    · simp only [hfix, hg]
    · rfl
    · rfl
  have hslot_inj : Function.Injective (fun p : Fin n × Fin (2 ^ d) => LISAddr.scratch p.1 p.2) := by
    intro p₁ p₂ h
    injection h with h1 h2
    exact Prod.ext h1 h2
  obtain ⟨hred_val, hred_root, hred_other⟩ :=
    batchedReduceSteps_spec d LISAddr.scratch hslot_inj lisReduceOp (true, 0)
      lisReduceOp_assoc lisReduceOp_comm lisReduceOp_lid lisReduceOp_rid mem₁
  let mem₂ := execSteps sRed mem₁
  have hmem₂_g : ∀ j, mem₂ (LISAddr.gReg j) = (false, st.val j) := fun j => by
    dsimp only [mem₂, sRed]
    rw [hred_other _ (fun _ _ h => by cases h), hmem₁_g j]
  have hmem₂_fix : ∀ j, mem₂ (LISAddr.fixedReg j) = (st.fixed j, 0) := fun j => by
    dsimp only [mem₂, sRed]
    rw [hred_other _ (fun _ _ h => by cases h), hmem₁_fix j]
  have hmem₂_root_fst : ∀ j,
      (mem₂ (LISAddr.scratch j ⟨0, Nat.two_pow_pos d⟩)).1 = true ↔
        ∀ i ∈ lisPre A j, st.fixed i = true := by
    intro j
    dsimp only [mem₂, sRed]
    rw [hred_root j, finFold_pad lisReduceOp_assoc lisReduceOp_rid hd _
      (fun t ht => by rw [hmem₁_sc j t, dite_eq_right (not_lt_of_ge ht)]),
      finFold_lisReduceOp_fst, finFold_and_eq_true_iff]
    constructor
    · intro hall i hi
      have hi' := hall i
      rw [hmem₁_sc j ⟨i.val, lt_of_lt_of_le i.isLt hd⟩, dite_eq_left i.isLt] at hi'
      simpa [hi] using hi'
    · intro hpre i
      rw [hmem₁_sc j ⟨i.val, lt_of_lt_of_le i.isLt hd⟩, dite_eq_left i.isLt]
      by_cases hi : i ∈ lisPre A j
      · simpa [hi] using hpre i hi
      · simp [hi]
  have hmem₂_root_snd : ∀ j,
      (mem₂ (LISAddr.scratch j ⟨0, Nat.two_pow_pos d⟩)).2 =
        (lisPre A j).sup fun i => st.val i + 1 := by
    intro j
    dsimp only [mem₂, sRed]
    rw [hred_root j, finFold_pad lisReduceOp_assoc lisReduceOp_rid hd _
      (fun t ht => by rw [hmem₁_sc j t, dite_eq_right (not_lt_of_ge ht)]),
      finFold_lisReduceOp_snd, finFold_max_eq_sup]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun i _ => ?_
      rw [hmem₁_sc j ⟨i.val, lt_of_lt_of_le i.isLt hd⟩, dite_eq_left i.isLt]
      by_cases hi : i ∈ lisPre A j
      · simpa [hi] using Finset.le_sup (f := fun k => st.val k + 1) hi
      · simp [hi]
    · refine Finset.sup_le fun i hi => ?_
      have hle := Finset.le_sup (f := fun k : Fin n =>
        (mem₁ (LISAddr.scratch j ⟨k.val, lt_of_lt_of_le k.isLt hd⟩)).2) (Finset.mem_univ i)
      rw [hmem₁_sc j ⟨i.val, lt_of_lt_of_le i.isLt hd⟩, dite_eq_left i.isLt] at hle
      simpa [hi] using hle
  have hwg_ex : sWG.ExclusiveWrites mem₂ := by
    intro p₁ p₂ a h₁ h₂
    simp only [sWG, lisWriteGStep] at h₁ h₂
    split_ifs at h₁ h₂ with hc₁ hc₂
    injection h₁ with ha₁
    injection h₂ with ha₂
    have heq : LISAddr.gReg p₁.1 = LISAddr.gReg p₂.1 := ha₁.trans ha₂.symm
    injection heq with h1
    exact Prod.ext h1 (Fin.ext (hc₁.1.trans hc₂.1.symm))
  let mem₃ := sWG.exec mem₂
  have hmem₃_fix : ∀ j, mem₃ (LISAddr.fixedReg j) = (st.fixed j, 0) := fun j => by
    rw [show mem₃ (LISAddr.fixedReg j) = mem₂ (LISAddr.fixedReg j) from
      sWG.exec_no_write fun p hp => by
        simp only [sWG, lisWriteGStep] at hp; split_ifs at hp; cases hp]
    exact hmem₂_fix j
  have hmem₃_root : ∀ j, mem₃ (LISAddr.scratch j ⟨0, Nat.two_pow_pos d⟩) =
      mem₂ (LISAddr.scratch j ⟨0, Nat.two_pow_pos d⟩) := fun j =>
    sWG.exec_no_write fun p hp => by simp only [sWG, lisWriteGStep] at hp; split_ifs at hp; cases hp
  have hmem₃_g : ∀ j, mem₃ (LISAddr.gReg j) = (false, (llp2LISStep A st).val j) := by
    intro j
    dsimp only [mem₃]
    simp only [llp2LISStep]
    by_cases hf : llp2LISForbidden A st.fixed j
    · rw [ite_eq_left hf]
      let p0 : Fin n × Fin (2 ^ d) := (j, ⟨0, Nat.two_pow_pos d⟩)
      have hcond : p0.2.val = 0 ∧ (mem₂ (sWG.read1 p0)).1 = false ∧
          (mem₂ (sWG.read2 p0)).1 = true := by
        refine ⟨rfl, ?_, (hmem₂_root_fst j).mpr hf.2⟩
        simp only [sWG, lisWriteGStep, p0, hmem₂_fix j]
        exact hf.1
      have hw : sWG.writeAddr p0 (mem₂ (sWG.read1 p0)) (mem₂ (sWG.read2 p0)) =
          some (LISAddr.gReg j) := by
        change (if p0.2.val = 0 ∧ (mem₂ (sWG.read1 p0)).1 = false ∧ (mem₂ (sWG.read2 p0)).1 = true
          then some (LISAddr.gReg j) else none) = some (LISAddr.gReg j)
        exact ite_eq_left hcond
      rw [sWG.exec_write hwg_ex hw]
      simp only [sWG, lisWriteGStep, p0, hmem₂_root_snd j]
    · rw [ite_eq_right hf]
      have hnw : ∀ p, sWG.writeAddr p (mem₂ (sWG.read1 p)) (mem₂ (sWG.read2 p)) ≠
          some (LISAddr.gReg j) := by
        intro p hp
        simp only [sWG, lisWriteGStep] at hp
        split_ifs at hp with hc
        injection hp with ha
        injection ha with hp1
        have hfix0 : st.fixed p.1 = false := by simpa [hmem₂_fix p.1] using hc.2.1
        have hpre0 : ∀ i ∈ lisPre A p.1, st.fixed i = true := (hmem₂_root_fst p.1).mp hc.2.2
        exact hf (hp1 ▸ ⟨hfix0, hpre0⟩)
      rw [sWG.exec_no_write hnw, hmem₂_g j]
  have hwf_ex : sWF.ExclusiveWrites mem₃ := by
    intro p₁ p₂ a h₁ h₂
    simp only [sWF, lisWriteFixedStep] at h₁ h₂
    split_ifs at h₁ h₂ with hc₁ hc₂
    injection h₁ with ha₁
    injection h₂ with ha₂
    have heq : LISAddr.fixedReg p₁.1 = LISAddr.fixedReg p₂.1 := ha₁.trans ha₂.symm
    injection heq with h1
    exact Prod.ext h1 (Fin.ext (hc₁.1.trans hc₂.1.symm))
  let mem₄ := sWF.exec mem₃
  have hmem₄_g : ∀ j, mem₄ (LISAddr.gReg j) = (false, (llp2LISStep A st).val j) := fun j => by
    rw [show mem₄ (LISAddr.gReg j) = mem₃ (LISAddr.gReg j) from
      sWF.exec_no_write fun p hp => by
        simp only [sWF, lisWriteFixedStep] at hp; split_ifs at hp; cases hp]
    exact hmem₃_g j
  have hmem₄_fix : ∀ j, mem₄ (LISAddr.fixedReg j) = ((llp2LISStep A st).fixed j, 0) := by
    intro j
    dsimp only [mem₄]
    simp only [llp2LISStep]
    by_cases hf : llp2LISForbidden A st.fixed j
    · rw [ite_eq_left hf]
      let p0 : Fin n × Fin (2 ^ d) := (j, ⟨0, Nat.two_pow_pos d⟩)
      have hcond : p0.2.val = 0 ∧ (mem₃ (sWF.read1 p0)).1 = false ∧
          (mem₃ (sWF.read2 p0)).1 = true := by
        refine ⟨rfl, ?_, ?_⟩
        · simp only [sWF, lisWriteFixedStep, p0, hmem₃_fix j]; exact hf.1
        · simp only [sWF, lisWriteFixedStep, p0, hmem₃_root j]
          exact (hmem₂_root_fst j).mpr hf.2
      have hw : sWF.writeAddr p0 (mem₃ (sWF.read1 p0)) (mem₃ (sWF.read2 p0)) =
          some (LISAddr.fixedReg j) := by
        change (if p0.2.val = 0 ∧ (mem₃ (sWF.read1 p0)).1 = false ∧ (mem₃ (sWF.read2 p0)).1 = true
          then some (LISAddr.fixedReg j) else none) = some (LISAddr.fixedReg j)
        exact ite_eq_left hcond
      rw [sWF.exec_write hwf_ex hw]
      rfl
    · rw [ite_eq_right hf]
      have hnw : ∀ p, sWF.writeAddr p (mem₃ (sWF.read1 p)) (mem₃ (sWF.read2 p)) ≠
          some (LISAddr.fixedReg j) := by
        intro p hp
        simp only [sWF, lisWriteFixedStep] at hp
        split_ifs at hp with hc
        injection hp with ha
        injection ha with hp1
        have hfix0 : st.fixed p.1 = false := by simpa [hmem₃_fix p.1] using hc.2.1
        have hpre0 : ∀ i ∈ lisPre A p.1, st.fixed i = true := by
          rw [hmem₃_root p.1] at hc
          exact (hmem₂_root_fst p.1).mp hc.2.2
        exact hf (hp1 ▸ ⟨hfix0, hpre0⟩)
      rw [sWF.exec_no_write hnw, hmem₃_fix j]
  have hwave_eq : lisCREWWave A d = [sLoad] ++ sRed ++ [sWG, sWF] := rfl
  have hexec_eq : execSteps (lisCREWWave A d) mem = mem₄ := by
    rw [hwave_eq, execSteps_append, execSteps_append]
    simp only [execSteps_cons, execSteps_nil]
    rfl
  refine ⟨?_, fun j => hexec_eq ▸ hmem₄_g j, fun j => hexec_eq ▸ hmem₄_fix j⟩
  rw [hwave_eq]
  refine validCREWExecution_append
    (validCREWExecution_append
      ((validCREWExecution_cons_iff _ _ _).mpr ⟨hload_ex, validCREWExecution_nil _⟩) ?_) ?_
  · simpa only [execSteps_cons, execSteps_nil] using hred_val
  · simp only [execSteps_append, execSteps_cons, execSteps_nil]
    exact (validCREWExecution_cons_iff _ _ _).mpr
      ⟨hwg_ex, (validCREWExecution_cons_iff _ _ _).mpr ⟨hwf_ex, validCREWExecution_nil _⟩⟩

/-- **Lemma 3 (`main.tex:549–551`)**: there exists a CREW parallel algorithm using strictly
read-write atomicity (`ValidCREWExecution`, decomposing each step into atomic `registerObj`
reads/writes) that solves the longest increasing subsequence problem for `A : Fin n → ℤ` in
exactly `Δ * (Nat.clog 2 n + 3)` parallel time (`O(Δ log n)`), where `Δ = lisGlobalLen A`. -/
theorem exists_parallel_lis_rw_algorithm {n : ℕ} (A : Fin n → ℤ) :
    let prog := llp2LISCREWProgram A
    let init := lisInitMem n (Nat.clog 2 n)
    ValidCREWExecution prog.steps init ∧
    prog.parallelTime = lisGlobalLen A * (Nat.clog 2 n + 3) ∧
    (∀ j : Fin n, (prog.run init (LISAddr.gReg j)).2 = lisEndLen A j) := by
  intro prog init
  have hd : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
  have hrep : ∀ r : ℕ,
      let steps := (List.replicate r (lisCREWWave A (Nat.clog 2 n))).flatten
      ValidCREWExecution steps init ∧
      (∀ j, execSteps steps init (LISAddr.gReg j) = (false, (llp2LISRun A r).val j)) ∧
      (∀ j, execSteps steps init (LISAddr.fixedReg j) = ((llp2LISRun A r).fixed j, 0)) := by
    intro r
    induction r with
    | zero =>
      simp only [List.replicate_zero, List.flatten_nil, validCREWExecution_nil, execSteps_nil]
      exact ⟨trivial, fun _ => rfl, fun _ => rfl⟩
    | succ r ih =>
      have hsplit : (List.replicate (r + 1) (lisCREWWave A (Nat.clog 2 n))).flatten =
          (List.replicate r (lisCREWWave A (Nat.clog 2 n))).flatten ++
            lisCREWWave A (Nat.clog 2 n) := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
      rw [hsplit]
      obtain ⟨hval, hg, hfix⟩ := ih
      obtain ⟨hw_val, hw_g, hw_fix⟩ := lisCREWWave_spec A (Nat.clog 2 n) hd (llp2LISRun A r)
        (execSteps (List.replicate r (lisCREWWave A (Nat.clog 2 n))).flatten init) hg hfix
      refine ⟨validCREWExecution_append hval hw_val, fun j => ?_, fun j => ?_⟩
      · rw [execSteps_append, hw_g j]; rfl
      · rw [execSteps_append, hw_fix j]; rfl
  obtain ⟨hval, hg, _⟩ := hrep (lisGlobalLen A)
  refine ⟨hval, ?_, fun j => ?_⟩
  · simp only [prog, CREWProgram.parallelTime_eq, llp2LISCREWProgram, List.length_flatten,
      List.map_replicate, List.sum_replicate, smul_eq_mul, lisCREWWave, List.length_append,
      List.length_cons, List.length_nil, batchedReduceSteps_length]
  · rw [CREWProgram.run_eq]
    dsimp only [prog, llp2LISCREWProgram]
    rw [hg j]
    have hfix := (llp2LISRun_spec A (lisGlobalLen A) j).1.mpr (lisEndLen_le_lisGlobalLen A j)
    exact (llp2LISRun_spec A (lisGlobalLen A) j).2 hfix

/-- Multi-wave CREW execution characterization for `lisCREWWave`: for any wave count `r : ℕ`,
running `r` waves of `lisCREWWave A (Nat.clog 2 n)` is a valid exclusive-write CREW execution,
the global termination guard `∀ j, fixedReg j = true` becomes true for the first time at wave
`r = lisGlobalLen A` (taking `lisGlobalLen A * (Nat.clog 2 n + 3)` steps, `O(Δ log n)`), and
for every `r ≥ lisGlobalLen A` every register `gReg j` holds `lisEndLen A j`. -/
theorem llp2LISCREWWave_iter_spec {n : ℕ} (A : Fin n → ℤ) (r : ℕ) :
    let d := Nat.clog 2 n
    let init := lisInitMem n d
    let steps := (List.replicate r (lisCREWWave A d)).flatten
    ValidCREWExecution steps init ∧
    steps.length = r * (d + 3) ∧
    (∀ j : Fin n, execSteps steps init (LISAddr.gReg j) = (false, (llp2LISRun A r).val j)) ∧
    (∀ j : Fin n, execSteps steps init (LISAddr.fixedReg j) = ((llp2LISRun A r).fixed j, 0)) ∧
    ((∀ j : Fin n, (execSteps steps init (LISAddr.fixedReg j)).1 = true) ↔
      lisGlobalLen A ≤ r) ∧
    (lisGlobalLen A ≤ r →
      ∀ j : Fin n, (execSteps steps init (LISAddr.gReg j)).2 = lisEndLen A j) := by
  intro d init steps
  have hd : n ≤ 2 ^ d := Nat.le_pow_clog (by omega) n
  have hrep : ∀ m : ℕ,
      let st := (List.replicate m (lisCREWWave A d)).flatten
      ValidCREWExecution st init ∧
      (∀ j, execSteps st init (LISAddr.gReg j) = (false, (llp2LISRun A m).val j)) ∧
      (∀ j, execSteps st init (LISAddr.fixedReg j) = ((llp2LISRun A m).fixed j, 0)) := by
    intro m
    induction m with
    | zero =>
      simp only [List.replicate_zero, List.flatten_nil, validCREWExecution_nil, execSteps_nil]
      exact ⟨trivial, fun _ => rfl, fun _ => rfl⟩
    | succ m ih =>
      have hsplit : (List.replicate (m + 1) (lisCREWWave A d)).flatten =
          (List.replicate m (lisCREWWave A d)).flatten ++ lisCREWWave A d := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
      rw [hsplit]
      obtain ⟨hval, hg, hfix⟩ := ih
      obtain ⟨hw_val, hw_g, hw_fix⟩ := lisCREWWave_spec A d hd (llp2LISRun A m)
        (execSteps (List.replicate m (lisCREWWave A d)).flatten init) hg hfix
      refine ⟨validCREWExecution_append hval hw_val, fun j => ?_, fun j => ?_⟩
      · rw [execSteps_append, hw_g j]; rfl
      · rw [execSteps_append, hw_fix j]; rfl
  obtain ⟨hval, hg, hfix⟩ := hrep r
  have hlen : steps.length = r * (d + 3) := by
    simp only [steps, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
      lisCREWWave, List.length_append, List.length_cons, List.length_nil, batchedReduceSteps_length]
  refine ⟨hval, hlen, hg, hfix, ?_, ?_⟩
  · constructor
    · intro hall
      refine Finset.sup_le fun j _ => ?_
      have hj := hall j
      rw [hfix j] at hj
      exact (llp2LISRun_spec A r j).1.mp hj
    · intro hle j
      rw [hfix j]
      exact (llp2LISRun_spec A r j).1.mpr (le_trans (lisEndLen_le_lisGlobalLen A j) hle)
  · intro hle j
    rw [hg j]
    exact (llp2LISRun_spec A r j).2
      ((llp2LISRun_spec A r j).1.mpr (le_trans (lisEndLen_le_lisGlobalLen A j) hle))

/-- Input-dimension-only (`n`-wave) CREW read-write parallel program for LIS: runs `n` identical
waves of `lisCREWWave`, using a schedule length independent of the answer `Δ = lisGlobalLen A`. -/
@[expose]
def llp2LISUniformCREWProgram {n : ℕ} (A : Fin n → ℤ) :
    CREWProgram (Fin n × Fin (2 ^ Nat.clog 2 n)) (LISAddr n (Nat.clog 2 n)) LISVal where
  steps := (List.replicate n (lisCREWWave A (Nat.clog 2 n))).flatten

/-- Correctness of the `Δ`-independent `n`-wave CREW LIS program `llp2LISUniformCREWProgram`:
it is a valid exclusive-write CREW execution of parallel time `n * (Nat.clog 2 n + 3)` that
stabilizes all `fixedReg` flags by wave `lisGlobalLen A ≤ n` and outputs `lisEndLen A`. -/
theorem llp2LISUniformCREWProgram_spec {n : ℕ} (A : Fin n → ℤ) :
    let prog := llp2LISUniformCREWProgram A
    let init := lisInitMem n (Nat.clog 2 n)
    ValidCREWExecution prog.steps init ∧
    prog.parallelTime = n * (Nat.clog 2 n + 3) ∧
    (∀ j : Fin n, (prog.run init (LISAddr.gReg j)).2 = lisEndLen A j) := by
  intro prog init
  obtain ⟨hval, hlen, _, _, _, hout⟩ := llp2LISCREWWave_iter_spec A n
  refine ⟨hval, hlen, fun j => ?_⟩
  rw [CREWProgram.run_eq]
  exact hout (lisGlobalLen_le_n A) j

end LISLemma3

/-! ### Lemma 4: Constrained LIS Predicates (`main.tex:554–571`) -/

section LISLemma4

/-- Predecessor set for odd-integer increasing subsequences (`main.tex:558`). -/
@[expose]
def lisOddPre {n : ℕ} (A : Fin n → ℤ) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => i < j ∧ Odd (A i) ∧ Odd (A j) ∧ A i < A j

/-- Membership characterization of `lisOddPre`. -/
theorem mem_lisOddPre_iff {n : ℕ} {A : Fin n → ℤ} {i j : Fin n} :
    i ∈ lisOddPre A j ↔ i < j ∧ Odd (A i) ∧ Odd (A j) ∧ A i < A j := by
  simp [lisOddPre]

/-- Length of the longest strictly increasing subsequence of odd integers in `A` ending at `j`
(`0` when `A j` is even). -/
def lisOddEndLen {n : ℕ} (A : Fin n → ℤ) : Fin n → ℕ
  | j =>
    if Odd (A j) then
      max 1 ((lisOddPre A j).attach.sup fun ⟨i, hi⟩ =>
        have : i.val < j.val := (Finset.mem_filter.mp hi).2.1
        lisOddEndLen A i + 1)
    else 0
termination_by j => j.val

/-- Unfolding recurrence for `lisOddEndLen`. -/
theorem lisOddEndLen_eq {n : ℕ} (A : Fin n → ℤ) (j : Fin n) :
    lisOddEndLen A j =
      if Odd (A j) then max 1 ((lisOddPre A j).sup fun i => lisOddEndLen A i + 1) else 0 := by
  rw [lisOddEndLen]
  split_ifs with hodd
  · congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun x _ => Finset.le_sup (f := fun i => lisOddEndLen A i + 1) x.2
    · refine Finset.sup_le fun i hi =>
        Finset.le_sup (f := fun x : {i // i ∈ lisOddPre A j} => lisOddEndLen A x.1 + 1)
          (Finset.mem_attach _ ⟨i, hi⟩)
  · rfl

/-- Direct constraint of Lemma 4(1) (`main.tex:558`): `G j` is at least the length of the longest
increasing subsequence of odd integers ending at `j`. -/
@[expose]
def lisOddDirectPred {n : ℕ} (A : Fin n → ℤ) (G : Fin n → ℕ) : Prop :=
  ∀ j, lisOddEndLen A j ≤ G j

/-- Recursive DP constraint for odd-integer LIS. -/
@[expose]
def lisOddDPPred {n : ℕ} (A : Fin n → ℤ) (G : Fin n → ℕ) : Prop :=
  (∀ j, Odd (A j) → 1 ≤ G j) ∧
  (∀ j, Odd (A j) → (lisOddPre A j).sup (fun i => G i + 1) ≤ G j)

/-- **Lemma 4(1) (`main.tex:558, 566`)**: for any fixed `j` and universally over all `j`, the
odd-integer LIS lower-bound predicate is lattice-linear. -/
theorem isLatticeLinear_lisOddDirectPred {n : ℕ} (A : Fin n → ℤ) (T : Fin n → ℕ) :
    IsLatticeLinear (boxLattice T) (lisOddDirectPred A) :=
  isLatticeLinear_iAll fun j => isLatticeLinear_const_le (boxLattice T) j (lisOddEndLen A j)

/-- The recursive DP predicate for odd-integer LIS is also lattice-linear, and its least feasible
vector is `lisOddEndLen A`. -/
theorem isLatticeLinear_lisOddDPPred {n : ℕ} (A : Fin n → ℤ) (T : Fin n → ℕ) :
    IsLatticeLinear (boxLattice T) (lisOddDPPred A) := by
  refine isLatticeLinear_and ?_ ?_
  · exact isLatticeLinear_iAll fun j =>
      isLatticeLinear_imp_const (isLatticeLinear_const_le (boxLattice T) j 1)
  · refine isLatticeLinear_iAll fun j => isLatticeLinear_imp_const ?_
    refine isLatticeLinear_ge_monotone (f := fun G => (lisOddPre A j).sup fun i => G i + 1) ?_ j
    intro G₁ _ G₂ _ hle
    exact Finset.sup_mono_fun fun i _ => Nat.add_le_add_right (hle i) 1

/-- `lisOddEndLen A` is the least feasible vector of `lisOddDPPred A` in `boxLattice T`. -/
theorem isLeast_lisOddDPPred_lisOddEndLen {n : ℕ} (A : Fin n → ℤ) {T : Fin n → ℕ}
    (hT : ∀ j, lisOddEndLen A j ≤ T j) :
    IsLeast {H ∈ boxLattice T | lisOddDPPred A H} (lisOddEndLen A) := by
  refine ⟨⟨⟨fun _ => Nat.zero_le _, hT⟩, ⟨fun j hodd => ?_, fun j hodd => ?_⟩⟩, ?_⟩
  · rw [lisOddEndLen_eq, ite_eq_left hodd]
    exact le_max_left _ _
  · rw [lisOddEndLen_eq, ite_eq_left hodd]
    exact le_max_right _ _
  · rintro H ⟨_, hH1, hHpre⟩ j
    induction hj : j.val using Nat.strong_induction_on generalizing j with
    | _ m ih =>
      rw [lisOddEndLen_eq]
      split_ifs with hodd
      · refine max_le (hH1 j hodd) (le_trans (Finset.sup_le fun i hi => ?_) (hHpre j hodd))
        have hilt : i.val < m := hj ▸ (Finset.mem_filter.mp hi).2.1
        have hi_le : lisOddEndLen A i ≤ H i := ih i.val hilt i rfl
        exact le_trans (Nat.add_le_add_right hi_le 1)
          (Finset.le_sup (f := fun k => H k + 1) hi)
      · exact Nat.zero_le _

/-- Predecessor set for gap-`k` increasing subsequences (`main.tex:569`):
edge `i → j` iff `i < j` and `A i + k ≤ A j`. -/
@[expose]
def lisGapPre {n : ℕ} (A : Fin n → ℤ) (k : ℤ) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => i < j ∧ A i + k ≤ A j

/-- Length of the longest gap-`k` increasing subsequence of `A` ending at `j`. -/
def lisGapEndLen {n : ℕ} (A : Fin n → ℤ) (k : ℤ) : Fin n → ℕ
  | j =>
    max 1 ((lisGapPre A k j).attach.sup fun ⟨i, hi⟩ =>
      have : i.val < j.val := (Finset.mem_filter.mp hi).2.1
      lisGapEndLen A k i + 1)
termination_by j => j.val

/-- Unfolding recurrence for `lisGapEndLen`. -/
theorem lisGapEndLen_eq {n : ℕ} (A : Fin n → ℤ) (k : ℤ) (j : Fin n) :
    lisGapEndLen A k j = max 1 ((lisGapPre A k j).sup fun i => lisGapEndLen A k i + 1) := by
  rw [lisGapEndLen]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun x _ => Finset.le_sup (f := fun i => lisGapEndLen A k i + 1) x.2
  · refine Finset.sup_le fun i hi =>
      Finset.le_sup (f := fun x : {i // i ∈ lisGapPre A k j} => lisGapEndLen A k x.1 + 1)
        (Finset.mem_attach _ ⟨i, hi⟩)

/-- Direct constraint of Lemma 4(2) (`main.tex:560`): `G j` is at least the length of the longest
subsequence ending at `j` whose consecutive elements increase by at least `k`. -/
@[expose]
def lisGapDirectPred {n : ℕ} (A : Fin n → ℤ) (k : ℤ) (G : Fin n → ℕ) : Prop :=
  ∀ j, lisGapEndLen A k j ≤ G j

/-- Recursive DP constraint on the redrawn DAG of Lemma 4(2) (`main.tex:569`). -/
@[expose]
def lisGapDPPred {n : ℕ} (A : Fin n → ℤ) (k : ℤ) (G : Fin n → ℕ) : Prop :=
  (∀ j, 1 ≤ G j) ∧ (∀ j, (lisGapPre A k j).sup (fun i => G i + 1) ≤ G j)

/-- **Lemma 4(2) (`main.tex:560, 569`)**: direct gap-`k` LIS lower bound is lattice-linear. -/
theorem isLatticeLinear_lisGapDirectPred {n : ℕ} (A : Fin n → ℤ) (k : ℤ) (T : Fin n → ℕ) :
    IsLatticeLinear (boxLattice T) (lisGapDirectPred A k) :=
  isLatticeLinear_iAll fun j => isLatticeLinear_const_le (boxLattice T) j (lisGapEndLen A k j)

/-- **Lemma 4(2) (`main.tex:560, 569`)**: the redrawn-DAG recursive predicate `lisGapDPPred A k`
is lattice-linear on `boxLattice T`. -/
theorem isLatticeLinear_lisGapDPPred {n : ℕ} (A : Fin n → ℤ) (k : ℤ) (T : Fin n → ℕ) :
    IsLatticeLinear (boxLattice T) (lisGapDPPred A k) := by
  refine isLatticeLinear_and ?_ ?_
  · exact isLatticeLinear_iAll fun j => isLatticeLinear_const_le (boxLattice T) j 1
  · refine isLatticeLinear_iAll fun j => ?_
    refine isLatticeLinear_ge_monotone (f := fun G => (lisGapPre A k j).sup fun i => G i + 1) ?_ j
    intro G₁ _ G₂ _ hle
    exact Finset.sup_mono_fun fun i _ => Nat.add_le_add_right (hle i) 1

/-- `lisGapEndLen A k` is the least feasible vector of `lisGapDPPred A k` in `boxLattice T`. -/
theorem isLeast_lisGapDPPred_lisGapEndLen {n : ℕ} (A : Fin n → ℤ) (k : ℤ) {T : Fin n → ℕ}
    (hT : ∀ j, lisGapEndLen A k j ≤ T j) :
    IsLeast {H ∈ boxLattice T | lisGapDPPred A k H} (lisGapEndLen A k) := by
  refine ⟨⟨⟨fun _ => Nat.zero_le _, hT⟩, ⟨fun j => ?_, fun j => ?_⟩⟩, ?_⟩
  · rw [lisGapEndLen_eq]; exact le_max_left _ _
  · rw [lisGapEndLen_eq]; exact le_max_right _ _
  · rintro H ⟨_, hH1, hHpre⟩ j
    induction hj : j.val using Nat.strong_induction_on generalizing j with
    | _ m ih =>
      rw [lisGapEndLen_eq]
      refine max_le (hH1 j) (le_trans (Finset.sup_le fun i hi => ?_) (hHpre j))
      have hilt : i.val < m := hj ▸ (Finset.mem_filter.mp hi).2.1
      have hi_le : lisGapEndLen A k i ≤ H i := ih i.val hilt i rfl
      exact le_trans (Nat.add_le_add_right hi_le 1)
        (Finset.le_sup (f := fun l => H l + 1) hi)

/-- Valid strictly increasing index subsequence of odd integers of `A` ending at `j`
(`main.tex:558`). -/
@[expose]
def IsOddIncIndexSubseqEnding {n : ℕ} (A : Fin n → ℤ) (j : Fin n) (s : List (Fin n)) : Prop :=
  s ≠ [] ∧ (∀ i ∈ s, Odd (A i)) ∧ s.Pairwise (fun i₁ i₂ => i₁ < i₂ ∧ A i₁ < A i₂) ∧
    s.getLast? = some j

/-- **Combinatorial exactness of Lemma 4(1) (`main.tex:558`)**: when `Odd (A j)`,
`lisOddEndLen A j` is the greatest length of an odd-integer strictly increasing subsequence ending
at `j`; when `¬ Odd (A j)`, no such subsequence exists (and `lisOddEndLen A j = 0`). -/
theorem lisOddEndLen_isGreatest {n : ℕ} (A : Fin n → ℤ) (j : Fin n) :
    (Odd (A j) → IsGreatest {m | ∃ s, IsOddIncIndexSubseqEnding A j s ∧ s.length = m}
      (lisOddEndLen A j)) ∧
    (¬ Odd (A j) → lisOddEndLen A j = 0 ∧ ∀ s, ¬ IsOddIncIndexSubseqEnding A j s) := by
  constructor
  · intro hodd
    constructor
    · induction hj : j.val using Nat.strong_induction_on generalizing j with
      | _ m ih =>
        rw [lisOddEndLen_eq, ite_eq_left hodd]
        by_cases hpre : (lisOddPre A j).Nonempty
        · obtain ⟨i₀, hi₀, hsup⟩ :=
            Finset.exists_mem_eq_sup (lisOddPre A j) hpre (fun i => lisOddEndLen A i + 1)
          have hle1 : 1 ≤ lisOddEndLen A i₀ + 1 := Nat.succ_le_succ (Nat.zero_le _)
          rw [hsup, max_eq_right hle1]
          have hmem := mem_lisOddPre_iff.mp hi₀
          have hilt : i₀.val < m := hj ▸ hmem.1
          obtain ⟨s, ⟨hsne, hsodd, hspw, hslast⟩, hslen⟩ := ih i₀.val hilt i₀ hmem.2.1 rfl
          refine ⟨s ++ [j], ⟨by simp, ?_, ?_, by simp⟩, by simp [hslen]⟩
          · intro x hx
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx_s | rfl
            · exact hsodd x hx_s
            · exact hodd
          · rw [List.pairwise_append]
            refine ⟨hspw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
            rw [List.mem_singleton] at hy
            subst hy
            have hx_le : x ≤ i₀ ∧ A x ≤ A i₀ := by
              obtain ⟨init, rfl⟩ := eq_dropLast_append_singleton_of_getLast? hsne hslast
              rw [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx_init | rfl
              · rw [List.pairwise_append] at hspw
                have hrel := hspw.2.2 x hx_init i₀ (List.mem_singleton_self i₀)
                exact ⟨le_of_lt hrel.1, le_of_lt hrel.2⟩
              · exact ⟨le_rfl, le_rfl⟩
            exact ⟨lt_of_le_of_lt hx_le.1 hmem.1, lt_of_le_of_lt hx_le.2 hmem.2.2.2⟩
        · have hempty : lisOddPre A j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpre
          rw [hempty, Finset.sup_empty, Nat.bot_eq_zero, max_eq_left (by omega)]
          exact ⟨[j], ⟨by simp, fun x hx => by rw [List.mem_singleton] at hx; exact hx ▸ hodd,
            List.pairwise_singleton _ _, by simp⟩, rfl⟩
    · rintro len ⟨s, ⟨hsne, hsodd, hspw, hslast⟩, rfl⟩
      obtain ⟨init, hs_eq⟩ := eq_dropLast_append_singleton_of_getLast? hsne hslast
      clear hsne hslast
      induction init using List.reverseRecOn generalizing j s with
      | nil =>
        rw [hs_eq, lisOddEndLen_eq, ite_eq_left hodd]
        exact le_max_left _ _
      | append_singleton pref i₀ ih =>
        rw [hs_eq] at hspw hsodd
        have hi₀_odd : Odd (A i₀) := hsodd i₀ (by simp)
        have hpw_pref : (pref ++ [i₀]).Pairwise (fun i₁ i₂ => i₁ < i₂ ∧ A i₁ < A i₂) :=
          (List.pairwise_append.mp hspw).1
        have hrel : i₀ < j ∧ A i₀ < A j :=
          (List.pairwise_append.mp hspw).2.2 i₀ (by simp) j (List.mem_singleton_self j)
        have hlen_pref : (pref ++ [i₀]).length ≤ lisOddEndLen A i₀ :=
          ih i₀ hi₀_odd (pref ++ [i₀]) (fun x hx => hsodd x (List.mem_append.mpr (Or.inl hx)))
            hpw_pref rfl
        have hmem : i₀ ∈ lisOddPre A j :=
          mem_lisOddPre_iff.mpr ⟨hrel.1, hi₀_odd, hodd, hrel.2⟩
        have hstep : lisOddEndLen A i₀ + 1 ≤ lisOddEndLen A j := by
          conv_rhs => rw [lisOddEndLen_eq, ite_eq_left hodd]
          exact le_trans (Finset.le_sup (f := fun x => lisOddEndLen A x + 1) hmem)
            (le_max_right _ _)
        rw [hs_eq]
        simp only [List.length_append, List.length_singleton] at hlen_pref ⊢
        omega
  · intro heven
    refine ⟨by rw [lisOddEndLen_eq, ite_eq_right heven], fun s ⟨hsne, hsodd, _, hslast⟩ => ?_⟩
    obtain ⟨init, rfl⟩ := eq_dropLast_append_singleton_of_getLast? hsne hslast
    exact heven (hsodd j (by simp))

/-- Valid gap-`k` index path ending at `j` (`main.tex:560, 569`): consecutive elements satisfy
`i₁ < i₂` and `A i₁ + k ≤ A i₂`. -/
@[expose]
def IsGapIncIndexSubseqEnding {n : ℕ} (A : Fin n → ℤ) (k : ℤ) (j : Fin n)
    (s : List (Fin n)) : Prop :=
  s ≠ [] ∧
  (∀ (p : ℕ) (hp : p + 1 < s.length),
    s[p] < s[p + 1] ∧ A s[p] + k ≤ A s[p + 1]) ∧
  s.getLast? = some j

/-- **Combinatorial exactness of Lemma 4(2) (`main.tex:560, 569`)**: `lisGapEndLen A k j` is the
greatest length among all gap-`k` index subsequences of `A` ending at `j`. -/
theorem lisGapEndLen_isGreatest {n : ℕ} (A : Fin n → ℤ) (k : ℤ) (j : Fin n) :
    IsGreatest {m | ∃ s, IsGapIncIndexSubseqEnding A k j s ∧ s.length = m}
      (lisGapEndLen A k j) := by
  constructor
  · induction hj : j.val using Nat.strong_induction_on generalizing j with
    | _ m ih =>
      rw [lisGapEndLen_eq]
      by_cases hpre : (lisGapPre A k j).Nonempty
      · obtain ⟨i₀, hi₀, hsup⟩ :=
          Finset.exists_mem_eq_sup (lisGapPre A k j) hpre (fun i => lisGapEndLen A k i + 1)
        have hle1 : 1 ≤ lisGapEndLen A k i₀ + 1 := Nat.succ_le_succ (Nat.zero_le _)
        rw [hsup, max_eq_right hle1]
        have hmem := (Finset.mem_filter.mp hi₀).2
        have hilt : i₀.val < m := hj ▸ hmem.1
        obtain ⟨s, ⟨hsne, hscon, hslast⟩, hslen⟩ := ih i₀.val hilt i₀ rfl
        refine ⟨s ++ [j], ⟨by simp, ?_, by simp⟩, by simp [hslen]⟩
        intro p hp
        rw [List.length_append, List.length_singleton] at hp
        by_cases hp1 : p + 1 < s.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hp1]
          exact hscon p hp1
        · obtain ⟨init, rfl⟩ := eq_dropLast_append_singleton_of_getLast? hsne hslast
          have hpeq : p = init.length := by simp at hp hp1; omega
          subst hpeq
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [List.getElem_append_right le_rfl, List.getElem_append_right (by omega)]
          simpa using hmem
      · have hempty : lisGapPre A k j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpre
        rw [hempty, Finset.sup_empty, Nat.bot_eq_zero, max_eq_left (by omega)]
        exact ⟨[j], ⟨by simp, fun p hp => by simp at hp, by simp⟩, rfl⟩
  · rintro len ⟨s, ⟨hsne, hscon, hslast⟩, rfl⟩
    obtain ⟨init, hs_eq⟩ := eq_dropLast_append_singleton_of_getLast? hsne hslast
    clear hsne hslast
    induction init using List.reverseRecOn generalizing j s with
    | nil =>
      rw [hs_eq, lisGapEndLen_eq]
      exact le_max_left _ _
    | append_singleton pref i₀ ih =>
      subst hs_eq
      have hp_lt : pref.length + 1 < ((pref ++ [i₀]) ++ [j]).length := by simp
      have hstep_rel := hscon pref.length hp_lt
      have hsp0 : ((pref ++ [i₀]) ++ [j])[pref.length] = i₀ := by
        rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
        simp
      have hsp1 : ((pref ++ [i₀]) ++ [j])[pref.length + 1] = j := by
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hsp0, hsp1] at hstep_rel
      have hcon_pref : ∀ (p : ℕ) (hp : p + 1 < (pref ++ [i₀]).length),
          (pref ++ [i₀])[p] < (pref ++ [i₀])[p + 1] ∧
            A (pref ++ [i₀])[p] + k ≤ A (pref ++ [i₀])[p + 1] := by
        intro p hp
        have hp' : p + 1 < ((pref ++ [i₀]) ++ [j]).length := by simp at hp; omega
        have h := hscon p hp'
        rwa [List.getElem_append_left (by omega), List.getElem_append_left hp] at h
      have hlen_pref : (pref ++ [i₀]).length ≤ lisGapEndLen A k i₀ :=
        ih i₀ (pref ++ [i₀]) hcon_pref rfl
      have hi₀_mem : i₀ ∈ lisGapPre A k j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep_rel⟩
      have hstep : lisGapEndLen A k i₀ + 1 ≤ lisGapEndLen A k j := by
        conv_rhs => rw [lisGapEndLen_eq]
        exact le_trans (Finset.le_sup (f := fun x => lisGapEndLen A k x + 1) hi₀_mem)
          (le_max_right _ _)
      simp only [List.length_append, List.length_singleton] at hlen_pref ⊢
      omega

end LISLemma4

attribute [nolint defsWithUnderscore]
  lisPre IsIncIndexSubseqEnding lisEndLen lisGlobalLen lisPred lisEqPred llpLISStep llpLISRun
  LLP2LISState.val LLP2LISState.fixed llp2LISInit llp2LISForbidden llp2LISStep llp2LISRun
  instDecidableEqLISAddr.decEq instDecidableEqLISAddr LISVal lisReduceOp lisLoadStep lisWriteGStep
  lisWriteFixedStep lisCREWWave llp2LISCREWProgram lisInitMem llp2LISUniformCREWProgram lisOddPre
  lisOddEndLen lisOddDirectPred lisOddDPPred lisGapPre lisGapEndLen lisGapDirectPred lisGapDPPred
  IsOddIncIndexSubseqEnding IsGapIncIndexSubseqEnding

end Papers.arxiv_2103_06264
