module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Lee, Samuel McCauley, Shikha
   Singh, Max Stein, "Telescoping Filter: A Practical Adaptive Filter", arXiv:2107.02866,
   https://arxiv.org/abs/2107.02866. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02866.UniformHash
public import CslibFrontier.DataStructure.ApproximateMembership.Spec
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem 1 (`thm:fprate`): Non-Adaptive Bound, `n = 1` Bound, and Universal Conditional Refutation

This module analyzes Theorem 1 (`thm:fprate`, `main.tex:526-559`) of Lee, McCauley, Singh, and
Stein, *Telescoping Filter: A Practical Adaptive Filter* (`arXiv:2107.02866`).

## Mathematical findings

1. **Predetermined (non-adaptive) queries — `nonAdaptive_falsePositive_prob_le`:**
   For any predetermined (oblivious) sequence of insertions and queries (with arbitrary
   repetitions) maintaining `|S| ≤ n`, every negative query `x_i ∉ S` is a false positive with
   probability at most `ε = 1 / m`. In particular, the TAF satisfies support optimality and meets
   the upstream `Cslib.DataStructure.ApproximateMembership.spec` contract on delete-free oblivious
   sequences (`nonAdaptive_satisfies_cslib_spec`).
2. **Single-element filter (`n = 1`) — `adaptive_falsePositive_prob_le_of_card_one`:**
   When `n = 1` and `|S| ≤ 1`, the `ε = 1 / m` false-positive bound holds even against arbitrary
   adaptive adversaries.
3. **Universal conditional / adaptivity-game refutation (`n ≥ 2`, `m ≥ 2`) —
   `thm_fprate_refuted_conditional`:**
   Conditioning on a single false positive `x ∉ S`, immediately re-querying `x` yields
   `Pr[FP₁ ∧ FP₀] > (1 / m) · Pr[FP₀]` (i.e. `Pr[FP₁ | FP₀] > ε`) for every `n ≥ 2` and `m ≥ 2`,
   refuting the adaptivity game (`main.tex:417-423`). Unconditional fixed-length adaptive
   refutations are proved in `Papers.arxiv_2107_02866.AdaptiveRefutation`.

## Main results

* `Papers.arxiv_2107_02866.nonAdaptive_hardCollision_prob_le`
* `Papers.arxiv_2107_02866.nonAdaptive_falsePositive_prob_le`
* `Papers.arxiv_2107_02866.nonAdaptive_satisfies_cslib_spec`
* `Papers.arxiv_2107_02866.adaptive_falsePositive_prob_le_of_card_one`
* `Papers.arxiv_2107_02866.thm_fprate_refuted_conditional`
-/

public section

namespace Papers.arxiv_2107_02866

open Finset
open scoped BigOperators ENNReal

/-! ### Part 1: Positive Non-Adaptive (Support-Optimal) False-Positive Bound -/

/-- Whether `x` is ever queried as a non-member while `y` is active and has selector value `k`
during the execution of `ops` from state `st` under hash `h`. -/
private def TestedAt {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) : List (TafOp U) → U → U → ℕ → Prop
  | [], _, _, _ => False
  | op :: rest, x, y, k =>
      (op = .query x ∧ x ∉ st.active ∧ y ∈ st.active ∧ st.selector y = k) ∨
      TestedAt h (step h st op).1 rest x y k

/-- Once `y ∈ st.active`, `selector y` never decreases across `runOps`. -/
private theorem selector_le_runOps_of_mem {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (ops : List (TafOp U)) {y : U}
    (hy : y ∈ st.active) :
    st.selector y ≤ (runOps h st ops).selector y := by
  induction ops generalizing st with
  | nil => rw [runOps_nil]
  | cons op rest ih =>
    have h1 : st.selector y ≤ (step h st op).1.selector y := by
      cases op with
      | insert x =>
        rw [step_insert]
        by_cases hxy : y = x
        · subst hxy
          rw [selector_insertElem_of_mem _ hy]
        · rw [selector_insertElem_of_ne _ hxy]
      | query x =>
        rw [step_query]
        exact selector_le_selector_adapt h st x y
    have hy' : y ∈ (step h st op).1.active := by
      cases op with
      | insert x => simp [hy]
      | query x => simp [hy]
    rw [runOps_cons]
    exact h1.trans (ih (step h st op).1 hy')

/-- If `x` was tested against `y` while `y` was active at selector `k`, and `y` is still at
selector `k` after `ops`, then `x` and `y` cannot have a hard collision at `k`. -/
private theorem not_hardCollision_of_testedAt {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (ops : List (TafOp U)) {x y : U} {k : ℕ}
    (htest : TestedAt h st ops x y k)
    (hsel : (runOps h st ops).selector y = k) :
    ¬ HardCollision h (runOps h st ops) x y := by
  induction ops generalizing st with
  | nil => exact False.elim htest
  | cons op rest ih =>
    rcases htest with ⟨rfl, hxnot, hy, hyk⟩ | hrest
    · intro hcoll
      rw [runOps_cons, step_query] at hsel hcoll
      dsimp only at hsel hcoll
      rw [hardCollision_iff] at hcoll
      obtain ⟨_, hq, hk, hrem⟩ := hcoll
      have hfin_eq : (⟨st.selector y, hyk.symm ▸ hsel ▸ hk⟩ : Fin K) =
          ⟨(runOps h (adapt h st x) rest).selector y, hk⟩ := Fin.ext (hyk.trans hsel.symm)
      have hcoll_here : HardCollision h st x y := by
        rw [hardCollision_iff]
        exact ⟨hy, hq, hyk.symm ▸ hsel ▸ hk, by rw [hfin_eq]; exact hrem⟩
      have hinc : (adapt h st x).selector y = k + 1 := by
        rw [selector_adapt_of_notMem h st hxnot y]
        simp only [hcoll_here, ↓reduceIte, hyk]
      have hy' : y ∈ (adapt h st x).active := by simp [hy]
      have hmono := selector_le_runOps_of_mem h (adapt h st x) rest hy'
      omega
    · rw [runOps_cons] at hsel ⊢
      exact ih (step h st op).1 hrest hsel

/-- If `¬ TestedAt h st ops x y k` (and `x ≠ y`), updating `h.rem x k` leaves both
`(runOps h st ops).selector y` and `¬ TestedAt h st ops x y k` invariant. -/
private theorem runOps_updateRem_of_not_testedAt {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (ops : List (TafOp U)) {x y : U} (hxy : x ≠ y)
    (k : Fin K) (v : Fin m)
    (hnot : ¬ TestedAt h st ops x y k) :
    (runOps (h.updateRem x k v) st ops).selector y = (runOps h st ops).selector y ∧
      ¬ TestedAt (h.updateRem x k v) st ops x y k := by
  have hgen : ∀ (ops : List (TafOp U)) (st₁ st₂ : FilterState U),
      st₁.active = st₂.active → st₁.selector y = st₂.selector y →
      ¬ TestedAt h st₁ ops x y k →
      (runOps (h.updateRem x k v) st₂ ops).selector y = (runOps h st₁ ops).selector y ∧
        ¬ TestedAt (h.updateRem x k v) st₂ ops x y k := by
    intro ops
    induction ops with
    | nil =>
      intro st₁ st₂ _ hsel _
      exact ⟨by rw [runOps_nil, runOps_nil]; exact hsel.symm, id⟩
    | cons op rest ih =>
      intro st₁ st₂ hact hsel hnt
      simp only [TestedAt, not_or] at hnt
      have hstep_act : (step h st₁ op).1.active = (step (h.updateRem x k v) st₂ op).1.active := by
        simp [hact]
      have hstep_sel :
          (step h st₁ op).1.selector y = (step (h.updateRem x k v) st₂ op).1.selector y := by
        cases op with
        | insert z =>
          rw [step_insert, step_insert]
          by_cases hyz : y = z
          · subst hyz
            by_cases hm1 : y ∈ st₁.active
            · have hm2 : y ∈ st₂.active := hact ▸ hm1
              rw [selector_insertElem_of_mem _ hm1, selector_insertElem_of_mem _ hm2, hsel]
            · have hm2 : y ∉ st₂.active := hact ▸ hm1
              rw [selector_insertElem_of_notMem _ hm1, selector_insertElem_of_notMem _ hm2]
          · rw [selector_insertElem_of_ne _ hyz, selector_insertElem_of_ne _ hyz, hsel]
        | query z =>
          rw [step_query, step_query]
          by_cases hmem1 : z ∈ st₁.active
          · have hmem2 : z ∈ st₂.active := hact ▸ hmem1
            rw [selector_adapt_of_mem _ _ hmem1, selector_adapt_of_mem _ _ hmem2, hsel]
          · have hmem2 : z ∉ st₂.active := hact ▸ hmem1
            rw [selector_adapt_of_notMem _ _ hmem1, selector_adapt_of_notMem _ _ hmem2]
            have hcoll : HardCollision h st₁ z y ↔
                HardCollision (h.updateRem x k v) st₂ z y := by
              rw [hardCollision_iff, hardCollision_iff]
              by_cases hzx : z = x
              · subst hzx
                by_cases hy1 : y ∈ st₁.active
                · have hne_k : st₁.selector y ≠ (k : ℕ) := by
                    intro heq
                    exact hnt.1 ⟨rfl, hmem1, hy1, heq⟩
                  constructor
                  · rintro ⟨_, hq, hk', hrem⟩
                    refine ⟨hact ▸ hy1, by simpa using hq, hsel ▸ hk', ?_⟩
                    have hne_fin : (⟨st₁.selector y, hk'⟩ : Fin K) ≠ k := fun hfin ↦
                      hne_k (congrArg Fin.val hfin)
                    have h1 : (h.updateRem z k v).rem z ⟨st₁.selector y, hk'⟩ =
                        h.rem z ⟨st₁.selector y, hk'⟩ :=
                      HashFn.rem_updateRem_of_ne_level h z hne_fin v
                    have h2 : (h.updateRem z k v).rem y ⟨st₁.selector y, hk'⟩ =
                        h.rem y ⟨st₁.selector y, hk'⟩ := by
                      rw [HashFn.rem_updateRem_of_ne_elem h hxy.symm k v]
                    simpa [← hsel, h1, h2] using hrem
                  · rintro ⟨hy2, hq, hk', hrem⟩
                    have hk1 : st₁.selector y < K := hsel.symm ▸ hk'
                    refine ⟨hy1, by simpa using hq, hk1, ?_⟩
                    have hne_fin : (⟨st₁.selector y, hk1⟩ : Fin K) ≠ k := fun hfin ↦
                      hne_k (congrArg Fin.val hfin)
                    have h1 : (h.updateRem z k v).rem z ⟨st₁.selector y, hk1⟩ =
                        h.rem z ⟨st₁.selector y, hk1⟩ :=
                      HashFn.rem_updateRem_of_ne_level h z hne_fin v
                    have h2 : (h.updateRem z k v).rem y ⟨st₁.selector y, hk1⟩ =
                        h.rem y ⟨st₁.selector y, hk1⟩ := by
                      rw [HashFn.rem_updateRem_of_ne_elem h hxy.symm k v]
                    simpa [← hsel, h1, h2] using hrem
                · have hy2 : y ∉ st₂.active := hact ▸ hy1
                  simp [hy1, hy2]
              · have hz' : (h.updateRem x k v).rem z = h.rem z :=
                  HashFn.rem_updateRem_of_ne_elem h hzx k v
                have hy' : (h.updateRem x k v).rem y = h.rem y :=
                  HashFn.rem_updateRem_of_ne_elem h hxy.symm k v
                simp [hact, hsel, hz', hy']
            simp only [hcoll, hsel]
      have hrec := ih (step h st₁ op).1 (step (h.updateRem x k v) st₂ op).1
        hstep_act hstep_sel hnt.2
      refine ⟨by rw [runOps_cons, runOps_cons]; exact hrec.1, ?_⟩
      simp only [TestedAt, not_or]
      refine ⟨?_, hrec.2⟩
      rintro ⟨hop, hx2, hy2, hsel2⟩
      exact hnt.1 ⟨hop, hact.symm ▸ hx2, hact.symm ▸ hy2, hsel.trans hsel2⟩
  exact hgen ops st st rfl rfl hnot

/-- Per-element hard-collision probability bound for predetermined operation sequences
(`main.tex:539`): for any `y ∈ activeBefore` and `x ∉ activeBefore` at query step `i`,
`Pr[HardCollision h (stateBefore h st ops i) x y] ≤ 1 / (n * m)`. -/
public theorem nonAdaptive_hardCollision_prob_le {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m]
    (st : FilterState U) (ops : List (TafOp U)) (i : ℕ) {x y : U}
    (hx : x ∉ activeAfter st.active (ops.take i))
    (hy : y ∈ activeAfter st.active (ops.take i)) :
    hashProb {h : HashFn U n m K | HardCollision h (stateBefore h st ops i) x y} ≤
      1 / ((n : ℝ) * (m : ℝ)) := by
  classical
  set pre := ops.take i
  have hxy : x ≠ y := fun heq ↦ hx (heq ▸ hy)
  let E : Fin K → HashFn U n m K → Prop := fun k h ↦
    h.quot x = h.quot y ∧ (runOps h st pre).selector y = (k : ℕ) ∧ ¬ TestedAt h st pre x y k
  have hsub : {h : HashFn U n m K | HardCollision h (stateBefore h st ops i) x y} ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin K)),
        {h : HashFn U n m K | E k h ∧ h.rem x k = h.rem y k} := by
    intro h hcoll
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hcoll ⊢
    rw [stateBefore_eq] at hcoll
    have hcoll' := (hardCollision_iff h (runOps h st pre) x y).1 hcoll
    obtain ⟨_, hq, hk, hrem⟩ := hcoll'
    refine ⟨⟨(runOps h st pre).selector y, hk⟩, ⟨hq, rfl, ?_⟩, hrem⟩
    intro htest
    exact not_hardCollision_of_testedAt h st pre htest rfl hcoll
  have hinv_E : ∀ (k : Fin K) (h : HashFn U n m K) (v : Fin m),
      E k (h.updateRem x k v) ↔ E k h := by
    intro k h v
    constructor
    · intro h'
      have hback := runOps_updateRem_of_not_testedAt (h.updateRem x k v) st pre hxy k
        (h.rem x k) h'.2.2
      simp only [HashFn.updateRem_updateRem, HashFn.updateRem_self] at hback
      exact ⟨by simpa using h'.1, hback.1.trans h'.2.1, hback.2⟩
    · intro h'
      have hfwd := runOps_updateRem_of_not_testedAt h st pre hxy k v h'.2.2
      exact ⟨by simpa using h'.1, hfwd.1.trans h'.2.1, hfwd.2⟩
  have hinv_tgt : ∀ (k : Fin K) (h : HashFn U n m K) (v : Fin m),
      (h.updateRem x k v).rem y k = h.rem y k := fun k h v ↦ by
    rw [HashFn.rem_updateRem_of_ne_elem h hxy.symm k v]
  have hdisj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint
      (fun k : Fin K ↦ {h : HashFn U n m K | E k h}) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro h h1 h2
    simp only [Set.mem_ofPred_eq, E] at h1 h2
    exact hne (Fin.ext (h1.2.1.symm.trans h2.2.1))
  have hunion_sub : (⋃ k ∈ (Finset.univ : Finset (Fin K)),
        {h : HashFn U n m K | E k h}) ⊆
      {h : HashFn U n m K | h.quot x = h.quot y} := by
    intro h hh
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq, E] at hh ⊢
    obtain ⟨_, hq, _, _⟩ := hh
    exact hq
  calc
    hashProb {h : HashFn U n m K | HardCollision h (stateBefore h st ops i) x y}
        ≤ hashProb (⋃ k ∈ (Finset.univ : Finset (Fin K)),
            {h : HashFn U n m K | E k h ∧ h.rem x k = h.rem y k}) := hashProb_mono hsub
    _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin K)),
          hashProb {h : HashFn U n m K | E k h ∧ h.rem x k = h.rem y k} :=
        hashProb_biUnion_le _ _
    _ = ∑ k ∈ (Finset.univ : Finset (Fin K)),
          (1 / (m : ℝ)) * hashProb {h : HashFn U n m K | E k h} :=
        Finset.sum_congr rfl fun k _ ↦
          hashProb_and_rem_eq x k (E k) (fun h ↦ h.rem y k) (hinv_E k) (hinv_tgt k)
    _ = (1 / (m : ℝ)) * ∑ k ∈ (Finset.univ : Finset (Fin K)),
          hashProb {h : HashFn U n m K | E k h} := (Finset.mul_sum _ _ _).symm
    _ = (1 / (m : ℝ)) * hashProb (⋃ k ∈ (Finset.univ : Finset (Fin K)),
          {h : HashFn U n m K | E k h}) := by
        rw [hashProb_biUnion_of_pairwiseDisjoint _ hdisj]
    _ ≤ (1 / (m : ℝ)) * hashProb {h : HashFn U n m K | h.quot x = h.quot y} :=
        mul_le_mul_of_nonneg_left (hashProb_mono hunion_sub) (by positivity)
    _ = (1 / (m : ℝ)) * (1 / (n : ℝ)) := by rw [hashProb_quot_eq hxy]
    _ = 1 / ((n : ℝ) * (m : ℝ)) := by ring

/-- Positive (non-adaptive / support-optimal) Theorem 1: for any predetermined sequence `ops` of
insertions and queries maintaining `|S| ≤ n`, every negative query `x ∉ S` at step `i` is a
false positive with probability at most `ε = 1 / m`. -/
public theorem nonAdaptive_falsePositive_prob_le {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m]
    (st : FilterState U) (ops : List (TafOp U)) (i : ℕ) {x : U}
    (hop : ops[i]? = some (.query x))
    (hx : x ∉ activeAfter st.active (ops.take i))
    (hcard : (activeAfter st.active (ops.take i)).card ≤ n) :
    hashProb {h : HashFn U n m K | answerAt h st ops i = true} ≤ 1 / (m : ℝ) := by
  classical
  set S := activeAfter st.active (ops.take i)
  have hsub : {h : HashFn U n m K | answerAt h st ops i = true} ⊆
      ⋃ y ∈ S, {h : HashFn U n m K | HardCollision h (stateBefore h st ops i) x y} := by
    intro h hh
    simp only [Set.mem_ofPred_eq, answerAt_of_query h st ops i hop, queryBool_eq_true_iff] at hh
    obtain ⟨y, hy, hcoll⟩ := hh
    have hyS : y ∈ S := by
      rw [stateBefore_eq, active_runOps] at hy
      exact hy
    exact Set.mem_biUnion hyS hcoll
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hcard_r : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
  calc
    hashProb {h : HashFn U n m K | answerAt h st ops i = true}
        ≤ hashProb (⋃ y ∈ S,
            {h : HashFn U n m K | HardCollision h (stateBefore h st ops i) x y}) :=
        hashProb_mono hsub
    _ ≤ ∑ y ∈ S, hashProb {h : HashFn U n m K | HardCollision h (stateBefore h st ops i) x y} :=
        hashProb_biUnion_le S _
    _ ≤ ∑ _y ∈ S, (1 / ((n : ℝ) * (m : ℝ))) :=
        Finset.sum_le_sum fun y hy ↦ nonAdaptive_hardCollision_prob_le st ops i hx hy
    _ = (S.card : ℝ) * (1 / ((n : ℝ) * (m : ℝ))) := by simp
    _ ≤ (n : ℝ) * (1 / ((n : ℝ) * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_r (by positivity)
    _ = 1 / (m : ℝ) := by
        field_simp [ne_of_gt hn_pos]

/-! ### Bridge to `Cslib.DataStructure.ApproximateMembership.spec` -/

/-- Convert a delete-free `Cslib.DataStructure.ApproximateMembership.Op U` to `TafOp (Fin U)`. -/
public def ofCslibOp {U : ℕ} :
    Cslib.DataStructure.ApproximateMembership.Op U → TafOp (Fin U)
  | .insert u => .insert u
  | .query u => .query u
  | .delete u => .query u

/-- Transcript generated by running a delete-free `Cslib` operation list on the TAF under `h`. -/
public def runCslibTranscript {U n m K : ℕ} (h : HashFn (Fin U) n m K)
    (st : FilterState (Fin U)) :
    List (Cslib.DataStructure.ApproximateMembership.Op U) →
      List (Cslib.DataStructure.ApproximateMembership.Label U)
  | [] => []
  | op :: rest =>
    match op with
    | .insert u => ⟨.insert u, ()⟩ :: runCslibTranscript h (insertElem st u) rest
    | .delete u => ⟨.delete u, ()⟩ :: runCslibTranscript h st rest
    | .query u =>
        ⟨.query u, queryBool h st u⟩ :: runCslibTranscript h (adapt h st u) rest

private theorem activeAfter_ofCslib {U : ℕ} (S : Finset (Fin U))
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U))
    (hnodel : ∀ u, .delete u ∉ ops) :
    activeAfter S (ops.map ofCslibOp) =
      Cslib.DataStructure.ApproximateMembership.activeSetFrom S ops := by
  induction ops generalizing S with
  | nil => simp
  | cons op rest ih =>
    have hrest : ∀ u, .delete u ∉ rest := fun u hu ↦ hnodel u (by simp [hu])
    cases op with
    | insert u =>
      simp only [List.map_cons, ofCslibOp, activeAfter_cons, stepActive_insert,
        Cslib.DataStructure.ApproximateMembership.activeSetFrom_cons,
        Cslib.DataStructure.ApproximateMembership.stepSet_insert]
      exact ih (insert u S) hrest
    | query u =>
      simp only [List.map_cons, ofCslibOp, activeAfter_cons, stepActive_query,
        Cslib.DataStructure.ApproximateMembership.activeSetFrom_cons,
        Cslib.DataStructure.ApproximateMembership.stepSet_query]
      exact ih S hrest
    | delete u => exact absurd (by simp) (hnodel u)

private theorem runCslibTranscript_getElem? {U n m K : ℕ} (h : HashFn (Fin U) n m K)
    (st : FilterState (Fin U))
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U))
    (hnodel : ∀ u, .delete u ∉ ops) (idx : ℕ) (u : Fin U)
    (hop : ops[idx]? = some (.query u)) :
    (runCslibTranscript h st ops)[idx]? =
      some ⟨.query u, answerAt h st (ops.map ofCslibOp) idx⟩ := by
  induction ops generalizing st idx with
  | nil => simp at hop
  | cons op rest ih =>
    have hrest : ∀ v, .delete v ∉ rest := fun v hv ↦ hnodel v (by simp [hv])
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hop
      subst hop
      simp only [runCslibTranscript, List.getElem?_cons_zero]
      rw [answerAt_of_query h st
        ((Cslib.DataStructure.ApproximateMembership.Op.query u :: rest).map ofCslibOp) 0 (x := u)
        (by simp [ofCslibOp]), stateBefore_eq, List.take_zero, runOps_nil]
    | succ idx =>
      simp only [List.getElem?_cons_succ] at hop
      have hmap_succ : ((op :: rest).map ofCslibOp)[idx + 1]? = some (.query u) := by
        simp [hop, ofCslibOp]
      have hmap_rest : (rest.map ofCslibOp)[idx]? = some (.query u) := by
        simp [hop, ofCslibOp]
      cases op with
      | insert v =>
        simp only [runCslibTranscript, List.getElem?_cons_succ]
        rw [ih (insertElem st v) hrest idx hop,
          answerAt_of_query h _ _ idx hmap_rest,
          answerAt_of_query h _ _ (idx + 1) hmap_succ,
          stateBefore_eq, stateBefore_eq]
        simp [ofCslibOp]
      | query v =>
        simp only [runCslibTranscript, List.getElem?_cons_succ]
        rw [ih (adapt h st v) hrest idx hop,
          answerAt_of_query h _ _ idx hmap_rest,
          answerAt_of_query h _ _ (idx + 1) hmap_succ,
          stateBefore_eq, stateBefore_eq]
        simp [ofCslibOp]
      | delete v => exact absurd (by simp) (hnodel v)

private theorem runCslibTranscript_matches {U n m K : ℕ} (h : HashFn (Fin U) n m K)
    (st : FilterState (Fin U))
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U)) :
    Cslib.DataStructure.TranscriptMatches ops (runCslibTranscript h st ops) := by
  induction ops generalizing st with
  | nil => simp [runCslibTranscript, Cslib.DataStructure.TranscriptMatches]
  | cons op rest ih =>
    cases op with
    | insert u =>
      simp only [runCslibTranscript, Cslib.DataStructure.TranscriptMatches, List.map_cons,
        List.cons.injEq, true_and]
      exact ih (insertElem st u)
    | delete u =>
      simp only [runCslibTranscript, Cslib.DataStructure.TranscriptMatches, List.map_cons,
        List.cons.injEq, true_and]
      exact ih st
    | query u =>
      simp only [runCslibTranscript, Cslib.DataStructure.TranscriptMatches, List.map_cons,
        List.cons.injEq, true_and]
      exact ih (adapt h st u)

/-- On any delete-free admissible operation sequence `ops` of length `< K`, the TAF under
`uniformHashLaw` satisfies the upstream `Cslib.DataStructure.ApproximateMembership.spec`
oblivious-sequence contract with zero false negatives and false-positive bound `1 / m`. -/
public theorem nonAdaptive_satisfies_cslib_spec {U n m K : ℕ} [NeZero n] [NeZero m]
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U))
    (hvalid : Cslib.DataStructure.ApproximateMembership.ValidOpSeq n ops)
    (hnodel : ∀ u, .delete u ∉ ops) (hK : ops.length < K) :
    (Cslib.DataStructure.ApproximateMembership.spec U n ((m : ℝ≥0∞)⁻¹)).Contract ops
      ((uniformHashLaw (Fin U) n m K).map fun h ↦
        runCslibTranscript h (FilterState.empty (Fin U)) ops) := by
  constructor
  · intro tr htr
    rw [PMF.mem_support_map_iff] at htr
    obtain ⟨h, _, rfl⟩ := htr
    refine ⟨runCslibTranscript_matches h _ ops, ?_⟩
    intro idx hidx u hop hmem
    rw [runCslibTranscript_getElem? h _ ops hnodel idx u hop]
    have htake_nodel : ∀ v, .delete v ∉ ops.take idx := fun v hv ↦
      hnodel v (List.mem_of_mem_take hv)
    have hact : (stateBefore h (FilterState.empty (Fin U)) (ops.map ofCslibOp) idx).active =
        Cslib.DataStructure.ApproximateMembership.activeSetBefore ops idx := by
      rw [stateBefore_eq, active_runOps, FilterState.active_empty, ← List.map_take]
      exact activeAfter_ofCslib ∅ (ops.take idx) htake_nodel
    have hsel_lt :
        (stateBefore h (FilterState.empty (Fin U)) (ops.map ofCslibOp) idx).selector u < K := by
      rw [stateBefore_eq]
      have hle := selector_runOps_le h (FilterState.empty (Fin U))
        ((ops.map ofCslibOp).take idx) u
      simp only [FilterState.selector_empty, zero_add, List.length_take, List.length_map] at hle
      omega
    have hmap_hop : (ops.map ofCslibOp)[idx]? = some (.query u) := by
      simp [hop, ofCslibOp]
    have hq : answerAt h (FilterState.empty (Fin U)) (ops.map ofCslibOp) idx = true := by
      rw [answerAt_of_query h _ _ idx hmap_hop]
      exact queryBool_eq_true_of_mem h _ (hact ▸ hmem) hsel_lt
    simp [hq]
  · intro idx hidx u hop hnotMem
    have htake_nodel : ∀ v, .delete v ∉ ops.take idx := fun v hv ↦
      hnodel v (List.mem_of_mem_take hv)
    have hact : activeAfter ∅ ((ops.map ofCslibOp).take idx) =
        Cslib.DataStructure.ApproximateMembership.activeSetBefore ops idx := by
      rw [← List.map_take]
      exact activeAfter_ofCslib ∅ (ops.take idx) htake_nodel
    have hcard : (activeAfter ∅ ((ops.map ofCslibOp).take idx)).card ≤ n := by
      rw [hact]
      exact Cslib.DataStructure.ApproximateMembership.card_activeSetBefore_le hvalid idx
    have hprob := nonAdaptive_falsePositive_prob_le (U := Fin U) (n := n) (m := m) (K := K)
      (FilterState.empty (Fin U)) (ops.map ofCslibOp) idx (x := u)
      (by simp [hop, ofCslibOp]) (by simpa [hact] using hnotMem) (by simpa using hcard)
    have hmap_eq : ((uniformHashLaw (Fin U) n m K).map fun h ↦
          runCslibTranscript h (FilterState.empty (Fin U)) ops).toOuterMeasure
        {tr | Cslib.DataStructure.ApproximateMembership.FalsePositiveAt tr idx u} =
        (uniformHashLaw (Fin U) n m K).toOuterMeasure
          {h | answerAt h (FilterState.empty (Fin U)) (ops.map ofCslibOp) idx = true} := by
      rw [PMF.toOuterMeasure_map_apply]
      congr 1
      ext h
      simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        Cslib.DataStructure.ApproximateMembership.FalsePositiveAt,
        runCslibTranscript_getElem? h _ ops hnodel idx u hop, Option.some.injEq,
        Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rw [hmap_eq]
    have hne_top : (uniformHashLaw (Fin U) n m K).toOuterMeasure
        {h | answerAt h (FilterState.empty (Fin U)) (ops.map ofCslibOp) idx = true} ≠ ⊤ :=
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have hm_ne : (m : ℝ≥0∞)⁻¹ ≠ ⊤ := by
      rw [ENNReal.inv_ne_top]
      exact_mod_cast NeZero.ne m
    rw [← ENNReal.toReal_le_toReal hne_top hm_ne]
    rw [hashProb_eq_toOuterMeasure] at hprob
    simpa [one_div] using hprob

/-! ### Part 2: Adaptive Bound When `n = 1` (Exact Boundary) -/

/-- Whether `x` was queried as a non-member while `y` was active at selector `k` during the first
`t` steps of an adaptive adversary `adv`. -/
private def AdaptiveTestedAt {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (adv : AdaptiveAdversary U) :
    ℕ → U → U → ℕ → Prop
  | 0, _, _, _ => False
  | t + 1, x, y, k =>
      let (st', hist) := runAdaptive h st adv t
      AdaptiveTestedAt h st adv t x y k ∨
        (adv.choose hist = x ∧ x ∉ st'.active ∧ y ∈ st'.active ∧ st'.selector y = k)

private theorem not_hardCollision_of_adaptiveTestedAt {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (adv : AdaptiveAdversary U) (t : ℕ)
    {x y : U} {k : ℕ}
    (htest : AdaptiveTestedAt h st adv t x y k)
    (hsel : (runAdaptive h st adv t).1.selector y = k) :
    ¬ HardCollision h (runAdaptive h st adv t).1 x y := by
  induction t with
  | zero => exact False.elim htest
  | succ t ih =>
    have hmono_step : (runAdaptive h st adv t).1.selector y ≤
        (runAdaptive h st adv (t + 1)).1.selector y := by
      rw [runAdaptive_succ]
      exact selector_le_selector_adapt h _ _ y
    rcases htest with hprev | ⟨hchoose, hxnot, hy, hyk⟩
    · intro hcoll
      have hsel_t : (runAdaptive h st adv t).1.selector y = k := by
        have hge : k ≤ (runAdaptive h st adv t).1.selector y := by
          clear ih hcoll hsel hmono_step
          induction t with
          | zero => exact False.elim hprev
          | succ s ihs =>
            rcases hprev with hp | ⟨_, _, _, hs⟩
            · rw [runAdaptive_succ]
              exact (ihs hp).trans (selector_le_selector_adapt h _ _ y)
            · rw [runAdaptive_succ]
              exact hs ▸ selector_le_selector_adapt h _ _ y
        omega
      rw [hardCollision_iff] at hcoll
      obtain ⟨hy', hq, hk, hrem⟩ := hcoll
      have hy_t : y ∈ (runAdaptive h st adv t).1.active := by
        simpa [active_fst_runAdaptive] using hy'
      refine ih hprev hsel_t ?_
      rw [hardCollision_iff]
      exact ⟨hy_t, hq, hsel_t.symm ▸ hsel ▸ hk, by simpa [hsel_t, hsel] using hrem⟩
    · intro hcoll
      rw [hardCollision_iff] at hcoll
      obtain ⟨_, hq, hk, hrem⟩ := hcoll
      have hcoll_here : HardCollision h (runAdaptive h st adv t).1 x y := by
        rw [hardCollision_iff]
        exact ⟨hy, hq, hyk.symm ▸ hsel ▸ hk, by simpa [hyk, hsel] using hrem⟩
      have hinc : (runAdaptive h st adv (t + 1)).1.selector y = k + 1 := by
        rw [runAdaptive_succ, hchoose, selector_adapt_of_notMem h _ hxnot y]
        simp only [hcoll_here, ↓reduceIte, hyk]
      omega

private theorem runAdaptive_updateRem_of_singleton {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (adv : AdaptiveAdversary U) (t : ℕ)
    {x y : U} (hxy : x ≠ y) (hS : st.active = {y}) (k : Fin K) (v : Fin m)
    (hnot : ¬ AdaptiveTestedAt h st adv t x y k) :
    runAdaptive (h.updateRem x k v) st adv t = runAdaptive h st adv t ∧
      ¬ AdaptiveTestedAt (h.updateRem x k v) st adv t x y k := by
  induction t with
  | zero => exact ⟨by rw [runAdaptive_zero, runAdaptive_zero], id⟩
  | succ t ih =>
    simp only [AdaptiveTestedAt, not_or] at hnot
    obtain ⟨hrec_run, hrec_nt⟩ := ih hnot.1
    set st' := (runAdaptive h st adv t).1
    set hist := (runAdaptive h st adv t).2
    set z := adv.choose hist
    have hact' : st'.active = {y} := by
      simp [st', active_fst_runAdaptive, hS]
    have hcoll_iff : HardCollision (h.updateRem x k v) st' z y ↔ HardCollision h st' z y := by
      rw [hardCollision_iff, hardCollision_iff]
      by_cases hzx : z = x
      · subst hzx
        have hy' : y ∈ st'.active := by simp [hact']
        by_cases hzmem : z ∈ st'.active
        · simp only [hact', Finset.mem_singleton] at hzmem
          exact absurd hzmem hxy
        · have hne_k : st'.selector y ≠ (k : ℕ) := fun heq ↦
            hnot.2 ⟨rfl, hzmem, hy', heq⟩
          constructor
          · rintro ⟨_, hq, hk', hrem⟩
            refine ⟨hy', by simpa using hq, hk', ?_⟩
            have hne_fin : (⟨st'.selector y, hk'⟩ : Fin K) ≠ k := fun hfin ↦
              hne_k (congrArg Fin.val hfin)
            have h1 := HashFn.rem_updateRem_of_ne_level h z hne_fin v
            have h2 : (h.updateRem z k v).rem y ⟨st'.selector y, hk'⟩ =
                h.rem y ⟨st'.selector y, hk'⟩ := by
              rw [HashFn.rem_updateRem_of_ne_elem h hxy.symm k v]
            simpa [h1, h2] using hrem
          · rintro ⟨_, hq, hk', hrem⟩
            refine ⟨hy', by simpa using hq, hk', ?_⟩
            have hne_fin : (⟨st'.selector y, hk'⟩ : Fin K) ≠ k := fun hfin ↦
              hne_k (congrArg Fin.val hfin)
            have h1 := HashFn.rem_updateRem_of_ne_level h z hne_fin v
            have h2 : (h.updateRem z k v).rem y ⟨st'.selector y, hk'⟩ =
                h.rem y ⟨st'.selector y, hk'⟩ := by
              rw [HashFn.rem_updateRem_of_ne_elem h hxy.symm k v]
            simpa [h1, h2] using hrem
      · have hz' := HashFn.rem_updateRem_of_ne_elem h hzx k v
        have hy' := HashFn.rem_updateRem_of_ne_elem h hxy.symm k v
        simp [hz', hy']
    have hq_eq : queryBool (h.updateRem x k v) st' z = queryBool h st' z := by
      apply Bool.eq_iff_iff.2
      simp only [queryBool_eq_true_iff, hact', Finset.mem_singleton, exists_eq_left, hcoll_iff]
    have hadapt_eq : adapt (h.updateRem x k v) st' z = adapt h st' z := by
      by_cases hzmem : z ∈ st'.active
      · rw [adapt_of_mem _ _ hzmem, adapt_of_mem _ _ hzmem]
      · ext w
        · simp
        · rw [selector_adapt_of_notMem _ _ hzmem, selector_adapt_of_notMem _ _ hzmem]
          by_cases hwy : w = y
          · subst hwy; simp [hcoll_iff]
          · have hwnot : w ∉ st'.active := by simp [hact', hwy]
            have h1 : ¬ HardCollision (h.updateRem x k v) st' z w := fun hc ↦
              hwnot ((hardCollision_iff _ _ _ _).1 hc).1
            have h2 : ¬ HardCollision h st' z w := fun hc ↦
              hwnot ((hardCollision_iff _ _ _ _).1 hc).1
            simp [h1, h2]
    refine ⟨?_, ?_⟩
    · rw [runAdaptive_succ, runAdaptive_succ, hrec_run]
      exact Prod.ext hadapt_eq (by rw [hq_eq])
    · simp only [AdaptiveTestedAt, not_or, hrec_run]
      exact ⟨hrec_nt, hnot.2⟩

/-- When `n = 1` and `|S| ≤ 1`, the TAF is genuinely adaptive: any adaptive adversary querying
outside `S` has false-positive probability at most `ε = 1 / m` at every step `t`. -/
public theorem adaptive_falsePositive_prob_le_of_card_one {U : Type*} [Fintype U] [DecidableEq U]
    {m K : ℕ} [NeZero m]
    (st : FilterState U) (adv : AdaptiveAdversary U) (t : ℕ)
    (hcard : st.active.card ≤ 1)
    (hdisj : ∀ hist, adv.choose hist ∉ st.active) :
    hashProb {h : HashFn U 1 m K | adaptiveAnswerAt h st adv t = true} ≤ 1 / (m : ℝ) := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
  · have hempty : st.active = ∅ := Finset.card_eq_zero.1 h0
    have hnone : {h : HashFn U 1 m K | adaptiveAnswerAt h st adv t = true} = ∅ := by
      ext h
      simp [adaptiveAnswerAt_eq, queryBool_eq_true_iff, active_fst_runAdaptive, hempty]
    rw [hnone, hashProb_empty]
    positivity
  · obtain ⟨y, hS⟩ := Finset.card_eq_one.1 h1
    let HSet : Finset (List Bool) :=
      Finset.univ.image fun h : HashFn U 1 m K ↦ (runAdaptive h st adv t).2
    let E : List Bool × Fin K → HashFn U 1 m K → Prop := fun p h ↦
      (runAdaptive h st adv t).2 = p.1 ∧
      (runAdaptive h st adv t).1.selector y = (p.2 : ℕ) ∧
      ¬ AdaptiveTestedAt h st adv t (adv.choose p.1) y p.2
    have hsub : {h : HashFn U 1 m K | adaptiveAnswerAt h st adv t = true} ⊆
        ⋃ p ∈ HSet ×ˢ (Finset.univ : Finset (Fin K)),
          {h : HashFn U 1 m K | E p h ∧ h.rem (adv.choose p.1) p.2 = h.rem y p.2} := by
      intro h hh
      simp only [Set.mem_ofPred_eq, adaptiveAnswerAt_eq, queryBool_eq_true_iff,
        active_fst_runAdaptive, hS, Finset.mem_singleton, exists_eq_left] at hh
      have hh' := (hardCollision_iff _ _ _ _).1 hh
      obtain ⟨_, _, hk, hrem⟩ := hh'
      set hist := (runAdaptive h st adv t).2
      have hmem_H : hist ∈ HSet := Finset.mem_image.2 ⟨h, Finset.mem_univ h, rfl⟩
      have hmem_p : (hist, (⟨(runAdaptive h st adv t).1.selector y, hk⟩ : Fin K)) ∈
          HSet ×ˢ (Finset.univ : Finset (Fin K)) :=
        Finset.mem_product.2 ⟨hmem_H, Finset.mem_univ _⟩
      refine Set.mem_biUnion hmem_p ?_
      refine ⟨⟨rfl, rfl, ?_⟩, hrem⟩
      intro htest
      exact not_hardCollision_of_adaptiveTestedAt h st adv t htest rfl hh
    have hxy : ∀ hist, adv.choose hist ≠ y := fun hist heq ↦
      hdisj hist (by simp [hS, heq])
    have hinv_E : ∀ (p : List Bool × Fin K) (h : HashFn U 1 m K) (v : Fin m),
        E p (h.updateRem (adv.choose p.1) p.2 v) ↔ E p h := by
      intro p h v
      constructor
      · intro h'
        have hback := runAdaptive_updateRem_of_singleton (h.updateRem (adv.choose p.1) p.2 v) st
          adv t (hxy p.1) hS p.2 (h.rem (adv.choose p.1) p.2) h'.2.2
        simp only [HashFn.updateRem_updateRem, HashFn.updateRem_self] at hback
        exact ⟨by rw [hback.1]; exact h'.1, by rw [hback.1]; exact h'.2.1, hback.2⟩
      · intro h'
        have hfwd := runAdaptive_updateRem_of_singleton h st adv t (hxy p.1) hS p.2 v h'.2.2
        exact ⟨by rw [hfwd.1]; exact h'.1, by rw [hfwd.1]; exact h'.2.1, hfwd.2⟩
    have hinv_tgt : ∀ (p : List Bool × Fin K) (h : HashFn U 1 m K) (v : Fin m),
        (h.updateRem (adv.choose p.1) p.2 v).rem y p.2 = h.rem y p.2 := fun p h v ↦ by
      rw [HashFn.rem_updateRem_of_ne_elem h (hxy p.1).symm p.2 v]
    have hdisj_E : ((HSet ×ˢ (Finset.univ : Finset (Fin K)) : Finset (List Bool × Fin K)) :
          Set (List Bool × Fin K)).PairwiseDisjoint
        (fun p ↦ {h : HashFn U 1 m K | E p h}) := by
      intro p₁ _ p₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro h h1 h2
      simp only [Set.mem_ofPred_eq, E] at h1 h2
      apply hne
      exact Prod.ext (h1.1.symm.trans h2.1) (Fin.ext (h1.2.1.symm.trans h2.2.1))
    calc
      hashProb {h : HashFn U 1 m K | adaptiveAnswerAt h st adv t = true}
          ≤ hashProb (⋃ p ∈ HSet ×ˢ (Finset.univ : Finset (Fin K)),
              {h : HashFn U 1 m K | E p h ∧ h.rem (adv.choose p.1) p.2 = h.rem y p.2}) :=
          hashProb_mono hsub
      _ ≤ ∑ p ∈ HSet ×ˢ (Finset.univ : Finset (Fin K)),
            hashProb {h : HashFn U 1 m K | E p h ∧ h.rem (adv.choose p.1) p.2 = h.rem y p.2} :=
          hashProb_biUnion_le _ _
      _ = ∑ p ∈ HSet ×ˢ (Finset.univ : Finset (Fin K)),
            (1 / (m : ℝ)) * hashProb {h : HashFn U 1 m K | E p h} :=
          Finset.sum_congr rfl fun p _ ↦
            hashProb_and_rem_eq (adv.choose p.1) p.2 (E p) (fun h ↦ h.rem y p.2)
              (hinv_E p) (hinv_tgt p)
      _ = (1 / (m : ℝ)) * ∑ p ∈ HSet ×ˢ (Finset.univ : Finset (Fin K)),
            hashProb {h : HashFn U 1 m K | E p h} := (Finset.mul_sum _ _ _).symm
      _ = (1 / (m : ℝ)) * hashProb (⋃ p ∈ HSet ×ˢ (Finset.univ : Finset (Fin K)),
            {h : HashFn U 1 m K | E p h}) := by
          rw [hashProb_biUnion_of_pairwiseDisjoint _ hdisj_E]
      _ ≤ (1 / (m : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (hashProb_le_one _) (by positivity)
      _ = 1 / (m : ℝ) := mul_one _

/-! ### Part 3: Universal Conditional / Adaptivity-Game Refutation (`n ≥ 2`, `m ≥ 2`) -/

/-- For every `n ≥ 2`, every `m ≥ 2` (`ε = 1 / m`), and every `K ≥ 2`, querying a single absent
element `x ∉ S` (with `|S| = n`) and immediately re-querying `x` upon a false positive yields a
conditional false-positive probability strictly exceeding `ε`:
`Pr[FP₁ ∧ FP₀] > (1 / m) · Pr[FP₀]` and `Pr[FP₀] > 0`.

This refutes the adaptivity-game claim of Theorem 1 (`thm:fprate`, `main.tex:417-423, 526-531`)
across all nontrivial parameter regimes. -/
public theorem thm_fprate_refuted_conditional {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hK : 2 ≤ K)
    (S : Finset U) (hS : S.card = n) {x : U} (hx : x ∉ S) :
    let st₀ := FilterState.ofSet S
    let FP₀ : Set (HashFn U n m K) := {h | queryBool h st₀ x = true}
    let FP₁ : Set (HashFn U n m K) := {h | queryBool h (adapt h st₀ x) x = true}
    0 < hashProb FP₀ ∧ (1 / (m : ℝ)) * hashProb FP₀ < hashProb (FP₀ ∩ FP₁) := by
  classical
  intro st₀ FP₀ FP₁
  have hK0 : (0 : ℕ) < K := by omega
  have hK1 : (1 : ℕ) < K := by omega
  let k0 : Fin K := ⟨0, hK0⟩
  let k1 : Fin K := ⟨1, hK1⟩
  have hk01 : k1 ≠ k0 := by intro h; have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
  let Base := (U → Fin n) × (U → {j : Fin K // j ≠ k1} → Fin m)
  let mkHash : Base → (U → Fin m) → HashFn U n m K := fun b f ↦
    ⟨b.1, fun u j ↦ if hj : j = k1 then f u else b.2 u ⟨j, hj⟩⟩
  let splitEquiv : HashFn U n m K ≃ Base × (U → Fin m) :=
    { toFun := fun h ↦ ((h.quot, fun u j ↦ h.rem u j.1), fun u ↦ h.rem u k1)
      invFun := fun p ↦ mkHash p.1 p.2
      left_inv := fun h ↦ by
        ext u j
        · rfl
        · dsimp [mkHash]; split_ifs with hj
          · subst hj; rfl
          · rfl
      right_inv := fun p ↦ by
        ext u j
        · rfl
        · dsimp [mkHash]
          have hne : j.1 ≠ k1 := j.2
          simp [hne]
        · simp [mkHash] }
  let collSet : Base → Finset U := fun b ↦
    S.filter fun y ↦ b.1 x = b.1 y ∧ b.2 x ⟨k0, hk01.symm⟩ = b.2 y ⟨k0, hk01.symm⟩
  have hFP0_iff : ∀ (b : Base) (f : U → Fin m),
      mkHash b f ∈ FP₀ ↔ (collSet b).Nonempty := by
    intro b f
    simp only [FP₀, Set.mem_ofPred_eq, queryBool_eq_true_iff, hardCollision_iff,
      st₀, FilterState.active_ofSet, FilterState.selector_ofSet, collSet, Finset.Nonempty,
      Finset.mem_filter]
    constructor
    · rintro ⟨y, hy, _, hq, _, hrem⟩
      refine ⟨y, hy, hq, ?_⟩
      simpa [mkHash, k0, hk01.symm] using hrem
    · rintro ⟨y, hy, hq, hrem⟩
      refine ⟨y, hy, hy, hq, hK0, ?_⟩
      simpa [mkHash, k0, hk01.symm] using hrem
  have hFP01_iff : ∀ (b : Base) (f : U → Fin m),
      mkHash b f ∈ FP₀ ∩ FP₁ ↔ ∃ y ∈ collSet b, f x = f y := by
    intro b f
    simp only [Set.mem_inter_iff, hFP0_iff]
    constructor
    · rintro ⟨_, h1⟩
      simp only [FP₁, Set.mem_ofPred_eq, queryBool_eq_true_iff, active_adapt,
        st₀, FilterState.active_ofSet, hardCollision_iff] at h1
      obtain ⟨y, hyS, _, hq, hk', hrem⟩ := h1
      have hsel_eq := selector_adapt_of_notMem (mkHash b f) st₀ (by simpa [st₀] using hx) y
      by_cases hc : HardCollision (mkHash b f) st₀ x y
      · have hsel1 : (adapt (mkHash b f) st₀ x).selector y = 1 := by
          simp only [hsel_eq, hc, ↓reduceIte, st₀, FilterState.selector_ofSet]
        have hfin1 : (⟨(adapt (mkHash b f) st₀ x).selector y, hk'⟩ : Fin K) = k1 := Fin.ext hsel1
        rw [hfin1] at hrem
        have hyC : y ∈ collSet b := by
          rw [hardCollision_iff] at hc
          obtain ⟨_, hq0, _, hrem0⟩ := hc
          refine Finset.mem_filter.2 ⟨hyS, hq0, ?_⟩
          simpa [mkHash, st₀, FilterState.selector_ofSet, k0, hk01.symm] using hrem0
        exact ⟨y, hyC, by simpa [mkHash, k1] using hrem⟩
      · have hsel0 : (adapt (mkHash b f) st₀ x).selector y = 0 := by
          simp only [hsel_eq, hc, ↓reduceIte, st₀, FilterState.selector_ofSet]
        have hfin0 : (⟨(adapt (mkHash b f) st₀ x).selector y, hk'⟩ : Fin K) = k0 := Fin.ext hsel0
        rw [hfin0] at hrem
        exact absurd ((hardCollision_iff _ _ _ _).2 ⟨by simpa [st₀] using hyS, hq,
          by simpa [st₀] using hK0, by simpa [st₀, k0] using hrem⟩) hc
    · rintro ⟨y, hyC, hfx⟩
      have hyS : y ∈ S := (Finset.mem_filter.1 hyC).1
      have hq : b.1 x = b.1 y := (Finset.mem_filter.1 hyC).2.1
      have hr0 : b.2 x ⟨k0, hk01.symm⟩ = b.2 y ⟨k0, hk01.symm⟩ := (Finset.mem_filter.1 hyC).2.2
      refine ⟨⟨y, hyC⟩, ?_⟩
      simp only [FP₁, Set.mem_ofPred_eq, queryBool_eq_true_iff, active_adapt,
        st₀, FilterState.active_ofSet, hardCollision_iff]
      have hc : HardCollision (mkHash b f) st₀ x y := by
        rw [hardCollision_iff]
        refine ⟨by simpa [st₀] using hyS, hq, by simpa [st₀] using hK0, ?_⟩
        simpa [mkHash, st₀, k0, hk01.symm] using hr0
      have hsel1 : (adapt (mkHash b f) st₀ x).selector y = 1 := by
        rw [selector_adapt_of_notMem _ _ (by simpa [st₀] using hx) y]
        simp [hc, st₀]
      have hk1' : (adapt (mkHash b f) st₀ x).selector y < K := by omega
      have hfin1 : (⟨(adapt (mkHash b f) st₀ x).selector y, hk1'⟩ : Fin K) = k1 := Fin.ext hsel1
      refine ⟨y, hyS, hyS, hq, hk1', ?_⟩
      rw [hfin1]
      simpa [mkHash, k1] using hfx
  have hfiber_prob : ∀ b : Base,
      ((Finset.univ.filter fun f : U → Fin m ↦ ∃ y ∈ collSet b, f x = f y).card : ℝ) /
        (Fintype.card (U → Fin m) : ℝ) =
      1 - (1 - 1 / (m : ℝ)) ^ (collSet b).card := by
    intro b
    have hxC : x ∉ collSet b := fun h ↦ hx (Finset.mem_filter.1 h).1
    have hden_f : (Fintype.card (U → Fin m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hEq_symm : (Finset.univ.filter fun f : U → Fin m ↦ ∃ y ∈ collSet b, f x = f y) =
        Finset.univ.filter fun f : U → Fin m ↦ ∃ y ∈ collSet b, f y = f x := by
      ext f; simp [eq_comm]
    rw [hEq_symm]
    have hdisj : Disjoint (Finset.univ.filter fun f : U → Fin m ↦ ∃ y ∈ collSet b, f y = f x)
        (Finset.univ.filter fun f : U → Fin m ↦ ∀ y ∈ collSet b, f y ≠ f x) := by
      rw [Finset.disjoint_left]
      intro f h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨y, hy, hfy⟩ := h1
      exact h2 y hy hfy
    have hunion : (Finset.univ.filter fun f : U → Fin m ↦ ∃ y ∈ collSet b, f y = f x) ∪
        (Finset.univ.filter fun f : U → Fin m ↦ ∀ y ∈ collSet b, f y ≠ f x) = Finset.univ := by
      ext f
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h : ∃ y ∈ collSet b, f y = f x
      · exact Or.inl h
      · push Not at h; exact Or.inr h
    have hcompl : (Finset.univ.filter fun f : U → Fin m ↦ ∃ y ∈ collSet b, f y = f x).card +
        (Finset.univ.filter fun f : U → Fin m ↦ ∀ y ∈ collSet b, f y ≠ f x).card =
        Fintype.card (U → Fin m) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hcast : ((Finset.univ.filter fun f : U → Fin m ↦ ∃ y ∈ collSet b, f y = f x).card : ℝ) +
        ((Finset.univ.filter fun f : U → Fin m ↦ ∀ y ∈ collSet b, f y ≠ f x).card : ℝ) =
        (Fintype.card (U → Fin m) : ℝ) := by
      exact_mod_cast hcompl
    have havoid : ((Finset.univ.filter fun f : U → Fin m ↦ ∀ y ∈ collSet b, f y ≠ f x).card : ℝ) /
        (Fintype.card (U → Fin m) : ℝ) = (1 - 1 / (m : ℝ)) ^ (collSet b).card := by
      have hceil := hashProb_selectorCeiling_eq_zero (U := U) (n := 1) (m := m) (K := 1)
        (collSet b) x hxC (by omega)
      rw [hashProb_eq_card_div] at hceil
      simp only [Set.mem_ofPred_eq, Nat.cast_one, one_mul] at hceil
      have hbij : (Finset.univ.filter fun h : HashFn U 1 m 1 ↦
            selectorCeiling h (collSet b) x = 0).card =
          (Finset.univ.filter fun f : U → Fin m ↦ ∀ y ∈ collSet b, f y ≠ f x).card := by
        refine Finset.card_bij (fun h _ u ↦ h.rem u ⟨0, by omega⟩) ?_ ?_ ?_
        · intro h hh
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
          rw [selectorCeiling_eq_iff h (collSet b) x (by omega)] at hh
          intro y hy hfy
          apply hh.2
          rw [levelHit_iff]
          exact ⟨y, hy, Subsingleton.elim _ _, hfy⟩
        · intro h₁ _ h₂ _ heq
          apply HashFn.ext
          · funext u; exact Subsingleton.elim _ _
          · funext u j
            have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
            rw [hj]; exact congrFun heq u
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          refine ⟨⟨fun _ ↦ 0, fun u _ ↦ f u⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [selectorCeiling_eq_iff _ (collSet b) x (by omega)]
          refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), ?_⟩
          rw [levelHit_iff]
          rintro ⟨y, hy, _, hfy⟩
          exact hf y hy hfy
      have hcard_eq : Fintype.card (HashFn U 1 m 1) = Fintype.card (U → Fin m) := by
        rw [Fintype.card_congr (HashFn.equivProd U 1 m 1), Fintype.card_prod]
        simp
      rw [hbij, hcard_eq] at hceil
      exact hceil
    rw [← havoid]
    field_simp [hden_f]
    linarith
  have hcard_tot : (Fintype.card (HashFn U n m K) : ℝ) =
      (Fintype.card Base : ℝ) * (Fintype.card (U → Fin m) : ℝ) := by
    have h1 : Fintype.card (HashFn U n m K) = Fintype.card Base * Fintype.card (U → Fin m) := by
      rw [Fintype.card_congr splitEquiv, Fintype.card_prod]
    exact_mod_cast h1
  have hden_B : (0 : ℝ) < Fintype.card Base := by
    have : Nonempty Base := ⟨(fun _ ↦ 0, fun _ _ ↦ 0)⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  have hden_f : (0 : ℝ) < Fintype.card (U → Fin m) := Nat.cast_pos.2 Fintype.card_pos
  have hP0 : hashProb FP₀ =
      (∑ b : Base, if (collSet b).Nonempty then (1 : ℝ) else 0) / (Fintype.card Base : ℝ) := by
    rw [hashProb_eq_card_div]
    have hnum : (Finset.univ.filter (· ∈ FP₀)).card =
        (∑ b : Base, if (collSet b).Nonempty then 1 else 0) * Fintype.card (U → Fin m) := by
      have h1 : (Finset.univ.filter (· ∈ FP₀)).card =
          (Finset.univ.filter fun p : Base × (U → Fin m) ↦ (collSet p.1).Nonempty).card := by
        refine Finset.card_bij (fun h _ ↦ splitEquiv h) ?_ ?_ ?_
        · intro h hh
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
          have hmk : mkHash (splitEquiv h).1 (splitEquiv h).2 = h := splitEquiv.left_inv h
          exact (hFP0_iff _ _).1 (hmk.symm ▸ hh)
        · intro h₁ _ h₂ _ heq; exact splitEquiv.injective heq
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨splitEquiv.symm p, ?_, splitEquiv.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hFP0_iff p.1 p.2).2 hp
      rw [h1, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ by
        split_ifs <;> simp
    rw [hnum, Nat.cast_mul, Nat.cast_sum, hcard_tot]
    have hcast_sum : (∑ b : Base, ((if (collSet b).Nonempty then 1 else 0 : ℕ) : ℝ)) =
        ∑ b : Base, if (collSet b).Nonempty then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
    rw [hcast_sum]
    field_simp [ne_of_gt hden_B, ne_of_gt hden_f]
  have hP01 : hashProb (FP₀ ∩ FP₁) =
      (∑ b : Base, (1 - (1 - 1 / (m : ℝ)) ^ (collSet b).card)) / (Fintype.card Base : ℝ) := by
    rw [hashProb_eq_card_div]
    have hnum : ((Finset.univ.filter (· ∈ FP₀ ∩ FP₁)).card : ℝ) /
        (Fintype.card (HashFn U n m K) : ℝ) =
        (∑ b : Base,
          ((Finset.univ.filter fun f : U → Fin m ↦ ∃ y ∈ collSet b, f x = f y).card : ℝ) /
          (Fintype.card (U → Fin m) : ℝ)) / (Fintype.card Base : ℝ) := by
      have h1 : (Finset.univ.filter (· ∈ FP₀ ∩ FP₁)).card =
          ∑ b : Base,
            (Finset.univ.filter fun f : U → Fin m ↦ ∃ y ∈ collSet b, f x = f y).card := by
        have h2 : (Finset.univ.filter (· ∈ FP₀ ∩ FP₁)).card =
            (Finset.univ.filter fun p : Base × (U → Fin m) ↦
              ∃ y ∈ collSet p.1, p.2 x = p.2 y).card := by
          refine Finset.card_bij (fun h _ ↦ splitEquiv h) ?_ ?_ ?_
          · intro h hh
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
            have hmk : mkHash (splitEquiv h).1 (splitEquiv h).2 = h := splitEquiv.left_inv h
            exact (hFP01_iff _ _).1 (hmk.symm ▸ hh)
          · intro h₁ _ h₂ _ heq; exact splitEquiv.injective heq
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨splitEquiv.symm p, ?_, splitEquiv.apply_symm_apply p⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hFP01_iff p.1 p.2).2 hp
        rw [h2, Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ ↦ by rw [Finset.card_filter]
      rw [h1, Nat.cast_sum, hcard_tot, mul_comm, ← div_div, Finset.sum_div]
    rw [hnum]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ hfiber_prob b
  let b₀ : Base := (fun _ ↦ 0, fun _ _ ↦ 0)
  have hb₀_coll : collSet b₀ = S := by
    ext y; simp [collSet, b₀]
  have hb₀_card : 2 ≤ (collSet b₀).card := by rw [hb₀_coll, hS]; exact hn
  have hb₀_ne : (collSet b₀).Nonempty := Finset.card_pos.1 (by omega)
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have h1m_pos : (0 : ℝ) < 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) < 1 := (div_lt_one (by linarith)).2 hm_gt1
    linarith
  have h1m_lt1 : 1 - 1 / (m : ℝ) < 1 := by
    have : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    linarith
  constructor
  · rw [hP0]
    refine div_pos ?_ hden_B
    have hterm : (0 : ℝ) < if (collSet b₀).Nonempty then 1 else 0 := by simp [hb₀_ne]
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun b : Base ↦ if (collSet b).Nonempty then (1 : ℝ) else 0)
        (fun b _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ b₀))
  · rw [hP0, hP01, mul_div_assoc', Finset.mul_sum]
    refine div_lt_div_of_pos_right ?_ hden_B
    refine Finset.sum_lt_sum ?_ ⟨b₀, Finset.mem_univ b₀, ?_⟩
    · intro b _
      by_cases hne : (collSet b).Nonempty
      · simp only [hne, ↓reduceIte, mul_one]
        have h1le : 1 ≤ (collSet b).card := Finset.card_pos.2 hne
        have hpow : (1 - 1 / (m : ℝ)) ^ (collSet b).card ≤ (1 - 1 / (m : ℝ)) ^ 1 :=
          pow_le_pow_of_le_one (le_of_lt h1m_pos) (le_of_lt h1m_lt1) h1le
        rw [pow_one] at hpow
        linarith
      · have h0 : (collSet b).card = 0 :=
          Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hne)
        simp [hne, h0]
    · simp only [hb₀_ne, ↓reduceIte, mul_one]
      have hpow_lt : (1 - 1 / (m : ℝ)) ^ (collSet b₀).card < (1 - 1 / (m : ℝ)) ^ 1 :=
        pow_lt_pow_right_of_lt_one₀ h1m_pos h1m_lt1 (by omega)
      rw [pow_one] at hpow_lt
      linarith

end Papers.arxiv_2107_02866
