module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Orcun Karaca, Sepide Azhdari,
   Maryam Kamgarpour, Giancarlo Ferrari-Trecate, "Actuator Placement for Structural
   Controllability beyond Strong Connectivity and towards Robustness", arXiv:2104.01850,
   https://arxiv.org/abs/2104.01850. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HypergraphBlocker
public import Papers.arxiv_2104_01850.AlternatingPath
public import Papers.arxiv_2104_01850.StructuralControllability

/-!
# Robust Backup Actuator Placement and Hitting Set Equivalence

This module completes Section IV (``) of Guo, Karaca,
Azhdari, Kamgarpour, and Ferrari-Trecate (`arXiv:2104.01850`) under standard Lean axioms, building
on `BackupDefs` and `AlternatingPath`:

1. **Matrix and graph feasible backup equivalence (Definition 4)**:
   `isMatrixFeasibleBackup_iff` connecting `IsMatrixFeasibleBackup` to `IsFeasibleBackup` via Lin's
   Structural Controllability Theorem.
2. **Walk characterization of DFR backups (Theorem 1, `SimpleGraph.Walk.IsPath` form)**:
   `IsBackupAlternatingEdges`, `IsBackupAlternatingWalk`,
   `exists_isBackupAlternatingWalk_iff_exists_isBackupAlternatingPath`,
   `theorem1_dfrBackup_iff_alternatingWalk`, and
   `theorem1_dfrBackup_iff_alternatingWalk_of_not_rightPerfect`.
3. **Source-SCC characterization of $\mathcal{F}(v_{\mathrm{off}})$**:
   `not_isAccessible_erase_of_unique_sourceSCC`,
   `feasibleBackupSet_eq_dfrBackupSet_inter_of_unique_sourceSCC`,
   `feasibleBackupSet_eq_dfrBackupSet_of_not_unique_sourceSCC`, and `feasibleBackupSet_eq_ite`,
   proving that $\mathcal{F}(v_{\mathrm{off}}) = \mathcal{D}(v_{\mathrm{off}}) \cap \mathcal{T}^i$
   when $v_{\mathrm{off}}$ is the unique primary actuator in a source SCC $\mathcal{T}^i$, and
   $\mathcal{F}(v_{\mathrm{off}}) = \mathcal{D}(v_{\mathrm{off}})$ otherwise.
4. **Hitting set equivalence for Problem `P2` (Corollary 1)**:
   `feasibleBackupFamily`, `isFeasibleP2_iff_forall_mem_feasibleBackupSet`,
   `isOptimalP2_iff_min_forall_mem_feasibleBackupSet`, `isFeasibleP2_iff_isHittingSet`, and
   `isOptimalP2_iff_minHittingSet` via `Set.IsHittingSet`.

## Main declarations

* `isMatrixFeasibleBackup_iff`.
* `IsBackupAlternatingEdges`, `IsBackupAlternatingWalk`, `isBackupAlternatingWalk_def`,
  `exists_isBackupAlternatingWalk_iff_exists_isBackupAlternatingPath`,
  `theorem1_dfrBackup_iff_alternatingWalk`,
  `theorem1_dfrBackup_iff_alternatingWalk_of_not_rightPerfect`.
* `not_isAccessible_erase_of_unique_sourceSCC`,
  `feasibleBackupSet_eq_dfrBackupSet_inter_of_unique_sourceSCC`,
  `feasibleBackupSet_eq_dfrBackupSet_of_not_unique_sourceSCC`, `feasibleBackupSet_eq_ite`.
* `feasibleBackupFamily`, `feasibleBackupFamily_def`,
  `isFeasibleP2_iff_forall_mem_feasibleBackupSet`,
  `isOptimalP2_iff_min_forall_mem_feasibleBackupSet`,
  `isFeasibleP2_iff_isHittingSet`, `isOptimalP2_iff_minHittingSet`.

## Source correspondence

* `root.tex`, Section IV (``):
  * Definition 4 (`root.tex` lines 417–419): `isMatrixFeasibleBackup_iff`.
  * Theorem 1 (``, `root.tex` lines 425–435):
    `IsBackupAlternatingEdges`, `IsBackupAlternatingWalk`,
    `exists_isBackupAlternatingWalk_iff_exists_isBackupAlternatingPath`,
    `theorem1_dfrBackup_iff_alternatingWalk`,
    `theorem1_dfrBackup_iff_alternatingWalk_of_not_rightPerfect`.
  * Source-SCC formula for $\mathcal{F}(v_{\mathrm{off}})$ (`root.tex` line 443):
    `not_isAccessible_erase_of_unique_sourceSCC`,
    `feasibleBackupSet_eq_dfrBackupSet_inter_of_unique_sourceSCC`,
    `feasibleBackupSet_eq_dfrBackupSet_of_not_unique_sourceSCC`, `feasibleBackupSet_eq_ite`.
  * Corollary 1 (``, `root.tex` lines 448–458):
    `feasibleBackupFamily`, `isFeasibleP2_iff_forall_mem_feasibleBackupSet`,
    `isOptimalP2_iff_min_forall_mem_feasibleBackupSet`,
    `isFeasibleP2_iff_isHittingSet`, `isOptimalP2_iff_minHittingSet`.

## Formalization notes

None.
-/

public section

open Finset Function Relation SimpleGraph

namespace Papers.arxiv_2104_01850

/-! ### Matrix and graph feasible backup equivalence (Definition 4) -/

section FeasibleBackupEquivalence
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Equivalence between matrix and graph feasible backup conditions via Lin's theorem. -/
theorem isMatrixFeasibleBackup_iff (A : Matrix V V ℝ) (S : Finset V) (v_off v : V) :
    IsMatrixFeasibleBackup A S v_off v ↔ IsFeasibleBackup (stateDigraph A) S v_off v := by
  simp only [isMatrixFeasibleBackup_def, isFeasibleBackup_def,
    isStructurallyControllable_actuatorMatrix_iff]

end FeasibleBackupEquivalence

/-! ### Theorem 1: Alternating-walk characterization of DFR backups -/

section Theorem1
variable {V : Type*}

/-- Alternating-edge condition along a walk in `auxBipartiteGraph D S` relative to `M₀`:
the first edge is outside `M₀`, the second is in `M₀`, and so on, ending in `M₀`. -/
def IsBackupAlternatingEdges {D : Digraph V} {S : Finset V}
    (M₀ : (auxBipartiteGraph D S).Subgraph) :
    ∀ {u v : AuxVert V}, (auxBipartiteGraph D S).Walk u v → Prop
  | _, _, .nil => True
  | _, _, .cons _ .nil => False
  | _, _, .cons (u := u) (v := mid) _ (.cons (v := next) _ rest) =>
    ¬ M₀.Adj u mid ∧ M₀.Adj mid next ∧ IsBackupAlternatingEdges M₀ rest

/-- Empty-walk simplification for `IsBackupAlternatingEdges`. -/
@[simp]
theorem isBackupAlternatingEdges_nil {D : Digraph V} {S : Finset V}
    (M₀ : (auxBipartiteGraph D S).Subgraph) (u : AuxVert V) :
    IsBackupAlternatingEdges M₀ (Walk.nil (u := u)) :=
  trivial

/-- Single-edge impossibility for `IsBackupAlternatingEdges`. -/
@[simp]
theorem not_isBackupAlternatingEdges_cons_nil {D : Digraph V} {S : Finset V}
    (M₀ : (auxBipartiteGraph D S).Subgraph) {u v : AuxVert V}
    (h : (auxBipartiteGraph D S).Adj u v) :
    ¬ IsBackupAlternatingEdges M₀ (Walk.cons h Walk.nil) :=
  id

/-- Two-step unfolding for `IsBackupAlternatingEdges`. -/
@[simp]
theorem isBackupAlternatingEdges_cons_cons {D : Digraph V} {S : Finset V}
    (M₀ : (auxBipartiteGraph D S).Subgraph) {u mid next v : AuxVert V}
    (h₁ : (auxBipartiteGraph D S).Adj u mid)
    (h₂ : (auxBipartiteGraph D S).Adj mid next)
    (rest : (auxBipartiteGraph D S).Walk next v) :
    IsBackupAlternatingEdges M₀ (Walk.cons h₁ (Walk.cons h₂ rest)) ↔
      ¬ M₀.Adj u mid ∧ M₀.Adj mid next ∧ IsBackupAlternatingEdges M₀ rest := by
  simp only [IsBackupAlternatingEdges]

/-- A simple `M₀`-alternating path in `auxBipartiteGraph D S` from `rightState v_off` to
`rightState v` (`SimpleGraph.Walk.IsPath` form). -/
def IsBackupAlternatingWalk (D : Digraph V) (S : Finset V)
    (M₀ : (auxBipartiteGraph D S).Subgraph) (v_off v : V)
    (w : (auxBipartiteGraph D S).Walk (rightState v_off) (rightState v)) : Prop :=
  w.IsPath ∧ ¬ w.Nil ∧ IsBackupAlternatingEdges M₀ w

/-- Definitional unfolding of `IsBackupAlternatingWalk`. -/
lemma isBackupAlternatingWalk_def (D : Digraph V) (S : Finset V)
    (M₀ : (auxBipartiteGraph D S).Subgraph) (v_off v : V)
    (w : (auxBipartiteGraph D S).Walk (rightState v_off) (rightState v)) :
    IsBackupAlternatingWalk D S M₀ v_off v w =
      (w.IsPath ∧ ¬ w.Nil ∧ IsBackupAlternatingEdges M₀ w) := by
  unfold IsBackupAlternatingWalk; rfl

private lemma leftState_ne_rightState (x y : V) : leftState x ≠ rightState y := by
  rw [leftState_def, rightState_def]
  exact Sum.inl_ne_inr

private lemma auxVert_cases (x : AuxVert V) :
    (∃ p : V, x = leftState p) ∨
    (∃ k : V, x = leftAct k) ∨
    (∃ q : V, x = rightState q) := by
  rcases x with (p | k) | q
  · exact Or.inl ⟨p, (leftState_def p).symm⟩
  · exact Or.inr (Or.inl ⟨k, (leftAct_def k).symm⟩)
  · exact Or.inr (Or.inr ⟨q, (rightState_def q).symm⟩)

private theorem exists_walk_of_isBackupAlternatingPath {D : Digraph V} {S : Finset V}
    {M₀ : (auxBipartiteGraph D S).Subgraph} :
    ∀ {steps : List (V × V)} {v_off v : V},
      IsBackupAlternatingPath D S M₀ v_off v steps →
      ∃ w : (auxBipartiteGraph D S).Walk (rightState v_off) (rightState v),
        IsBackupAlternatingWalk D S M₀ v_off v w ∧
        ∀ x ∈ w.support,
          (∃ p ∈ steps.map Prod.fst, x = leftState p) ∨
          (∃ q ∈ v_off :: steps.map Prod.snd, x = rightState q)
  | [], _, _, hpath => by
    rw [isBackupAlternatingPath_def] at hpath
    exact (hpath.1 rfl).elim
  | [(p, q)], v_off, v, hpath => by
    rw [isBackupAlternatingPath_def] at hpath
    obtain ⟨_, hlast, _, hq_nodup, hstep⟩ := hpath
    have hqv : q = v := hlast
    subst hqv
    obtain ⟨h1, hnot, hm⟩ := hstep ⟨0, by simp⟩
    simp only [↓reduceDIte] at h1 hnot hm
    let w : (auxBipartiteGraph D S).Walk (rightState v_off) (rightState q) :=
      .cons h1 (.cons (M₀.adj_sub hm) .nil)
    have hvoff_ne_q : v_off ≠ q := by
      simpa using (List.nodup_cons.mp hq_nodup).1
    have hw_path : w.IsPath := by
      refine .cons (.cons .nil ?_) ?_
      · simp [(leftState_ne_rightState p q)]
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h)
        · exact (leftState_ne_rightState p v_off h.symm).elim
        · exact hvoff_ne_q (rightState_injective h)
    refine ⟨w, ?_, fun x hx ↦ ?_⟩
    · rw [isBackupAlternatingWalk_def]
      exact ⟨hw_path, Walk.not_nil_cons, hnot, hm, trivial⟩
    · dsimp only [w] at hx
      rw [Walk.support_cons, Walk.support_cons, Walk.support_nil] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr ⟨v_off, List.mem_cons_self, rfl⟩
      · exact Or.inl ⟨p, by simp, rfl⟩
      · exact Or.inr ⟨q, by simp, rfl⟩
  | (p, q) :: (p', q') :: rest, v_off, v, hpath => by
    rw [isBackupAlternatingPath_def] at hpath
    obtain ⟨_, hlast, hp_nodup, hq_nodup, hstep⟩ := hpath
    let tail := (p', q') :: rest
    have hpath_tail : IsBackupAlternatingPath D S M₀ q v tail := by
      rw [isBackupAlternatingPath_def]
      refine ⟨List.cons_ne_nil _ _, hlast, (List.nodup_cons.mp hp_nodup).2,
        (List.nodup_cons.mp hq_nodup).2, fun j ↦ ?_⟩
      have hj := hstep ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      dsimp only at hj ⊢
      have hprev_eq : (if _h0 : j.1 + 1 = 0 then v_off
          else ((p, q) :: tail)[j.1 + 1 - 1].2) =
          (if _h0 : j.1 = 0 then q else tail[j.1 - 1].2) := by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
          simp [hm]
      rwa [hprev_eq] at hj
    obtain ⟨w_tail, hw_tail_walk, hw_tail_supp⟩ :=
      exists_walk_of_isBackupAlternatingPath hpath_tail
    rw [isBackupAlternatingWalk_def] at hw_tail_walk
    obtain ⟨hw_tail_path, _, hw_tail_alt⟩ := hw_tail_walk
    obtain ⟨h1, hnot, hm⟩ := hstep ⟨0, by simp⟩
    simp only [↓reduceDIte] at h1 hnot hm
    let w : (auxBipartiteGraph D S).Walk (rightState v_off) (rightState v) :=
      .cons h1 (.cons (M₀.adj_sub hm) w_tail)
    have hvoff_not_tail : rightState v_off ∉ w_tail.support := by
      intro hmem
      rcases hw_tail_supp _ hmem with ⟨p₀, -, h⟩ | ⟨q₀, hq₀, h⟩
      · exact (leftState_ne_rightState p₀ v_off h.symm).elim
      · exact (List.nodup_cons.mp hq_nodup).1 (rightState_injective h ▸ hq₀)
    have hp_not_tail : leftState p ∉ w_tail.support := by
      intro hmem
      rcases hw_tail_supp _ hmem with ⟨p₀, hp₀, h⟩ | ⟨q₀, -, h⟩
      · exact (List.nodup_cons.mp hp_nodup).1 (leftState_injective h ▸ hp₀)
      · exact (leftState_ne_rightState p q₀ h).elim
    have hw_path : w.IsPath := by
      refine .cons (.cons hw_tail_path hp_not_tail) ?_
      simp only [Walk.support_cons, List.mem_cons, not_or]
      exact ⟨(leftState_ne_rightState p v_off).symm, hvoff_not_tail⟩
    refine ⟨w, ?_, fun x hx ↦ ?_⟩
    · rw [isBackupAlternatingWalk_def]
      exact ⟨hw_path, Walk.not_nil_cons, hnot, hm, hw_tail_alt⟩
    · dsimp only [w] at hx
      rw [Walk.support_cons, Walk.support_cons] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx_tail
      · exact Or.inr ⟨v_off, List.mem_cons_self, rfl⟩
      · exact Or.inl ⟨p, List.mem_cons_self, rfl⟩
      · rcases hw_tail_supp x hx_tail with ⟨p₀, hp₀, rfl⟩ | ⟨q₀, hq₀, rfl⟩
        · exact Or.inl ⟨p₀, List.mem_cons_of_mem _ hp₀, rfl⟩
        · exact Or.inr ⟨q₀, List.mem_cons_of_mem _ hq₀, rfl⟩

private theorem exists_isBackupAlternatingPath_of_walk {D : Digraph V} {S : Finset V}
    {M₀ : (auxBipartiteGraph D S).Subgraph} :
    ∀ {n : ℕ} {v_off v : V}
      (w : (auxBipartiteGraph D S).Walk (rightState v_off) (rightState v)),
      w.length = n →
      IsBackupAlternatingWalk D S M₀ v_off v w →
      ∃ steps : List (V × V),
        IsBackupAlternatingPath D S M₀ v_off v steps ∧
        (∀ p ∈ steps.map Prod.fst, leftState p ∈ w.support) ∧
        (∀ q ∈ v_off :: steps.map Prod.snd, rightState q ∈ w.support) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v_off v w hlen hwalk
    rw [isBackupAlternatingWalk_def] at hwalk
    obtain ⟨hw_path, hw_ne, hw_alt⟩ := hwalk
    have hmain : ∀ (u v' : AuxVert V) (w' : (auxBipartiteGraph D S).Walk u v'),
        u = rightState v_off → v' = rightState v →
        w'.length = n → w'.IsPath → ¬ w'.Nil → IsBackupAlternatingEdges M₀ w' →
        ∃ steps : List (V × V),
          IsBackupAlternatingPath D S M₀ v_off v steps ∧
          (∀ p ∈ steps.map Prod.fst, leftState p ∈ w'.support) ∧
          (∀ q ∈ v_off :: steps.map Prod.snd, rightState q ∈ w'.support) := by
      intro u v' w' hu hv hlen' hw_path' hw_ne' hw_alt'
      cases w' with
      | nil => exact (hw_ne' Walk.nil_nil).elim
      | @cons _ mid _ h1 w1 =>
        subst hu
        cases w1 with
        | nil => exact False.elim hw_alt'
        | @cons _ next _ h2 rest =>
          obtain ⟨hnot, hm, hrest_alt⟩ := hw_alt'
          rcases auxVert_cases mid with ⟨p, rfl⟩ | ⟨k, rfl⟩ | ⟨j, rfl⟩
          · rcases auxVert_cases next with ⟨p', rfl⟩ | ⟨k', rfl⟩ | ⟨q, rfl⟩
            · rw [leftState_def, leftState_def] at h2
              exact (not_auxBipartiteGraph_adj_inl D S _ _ h2).elim
            · rw [leftState_def, leftAct_def] at h2
              exact (not_auxBipartiteGraph_adj_inl D S _ _ h2).elim
            · rw [Walk.isPath_def] at hw_path'
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hw_path'
              obtain ⟨⟨-, hvoff_not_rest⟩, hp_not_rest, hrest_nodup⟩ := hw_path'
              cases rest with
              | nil =>
                have hqv : q = v := rightState_injective hv
                subst hqv
                have hvoff_ne : v_off ≠ q := fun h ↦
                  hvoff_not_rest (h ▸ Walk.start_mem_support _)
                refine ⟨[(p, q)], ?_, fun p₀ hp₀ ↦ ?_, fun q₀ hq₀ ↦ ?_⟩
                · rw [isBackupAlternatingPath_def]
                  refine ⟨List.cons_ne_nil _ _, rfl, List.nodup_singleton p,
                    List.nodup_cons.mpr ⟨by simp [hvoff_ne], List.nodup_singleton q⟩, fun i ↦ ?_⟩
                  obtain ⟨ival, hi_lt⟩ := i
                  rcases ival with _ | idx
                  · simp [h1, hnot, hm]
                  · exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi_lt)).elim
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hp₀
                  subst hp₀
                  simp
                · simp only [List.map_cons, List.map_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hq₀
                  rcases hq₀ with rfl | rfl <;> simp
              | @cons _ mid2 _ h3 rest2 =>
                subst hv
                let rest' := Walk.cons h3 rest2
                have hrest_lt : rest'.length < n := by simp [← hlen', rest']
                have hrest_walk : IsBackupAlternatingWalk D S M₀ q v rest' := by
                  rw [isBackupAlternatingWalk_def]
                  exact ⟨(Walk.isPath_def rest').mpr hrest_nodup, Walk.not_nil_cons, hrest_alt⟩
                obtain ⟨steps', hpath', hp_supp', hq_supp'⟩ :=
                  ih rest'.length hrest_lt rest' rfl hrest_walk
                rw [isBackupAlternatingPath_def] at hpath'
                obtain ⟨hne', hlast', hp_nodup', hq_nodup', hstep'⟩ := hpath'
                have hp_not_mem : p ∉ steps'.map Prod.fst := fun hmem ↦
                  hp_not_rest (hp_supp' p hmem)
                have hvoff_not_mem : v_off ∉ q :: steps'.map Prod.snd := fun hmem ↦
                  hvoff_not_rest (hq_supp' v_off hmem)
                refine ⟨(p, q) :: steps', ?_, fun p₀ hp₀ ↦ ?_, fun q₀ hq₀ ↦ ?_⟩
                · rw [isBackupAlternatingPath_def]
                  refine ⟨List.cons_ne_nil _ _, ?_,
                    List.nodup_cons.mpr ⟨hp_not_mem, hp_nodup'⟩,
                    List.nodup_cons.mpr ⟨hvoff_not_mem, hq_nodup'⟩, fun i ↦ ?_⟩
                  · simpa [List.getLast_cons hne'] using hlast'
                  · obtain ⟨ival, hi_lt⟩ := i
                    rcases ival with _ | m
                    · simp [h1, hnot, hm]
                    · have hm_lt : m < steps'.length := Nat.lt_of_succ_lt_succ hi_lt
                      have hs := hstep' ⟨m, hm_lt⟩
                      dsimp only at hs ⊢
                      rcases m with _ | r <;> simpa using hs
                · simp only [List.map_cons, List.mem_cons] at hp₀
                  rcases hp₀ with rfl | hp₀'
                  · simp
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hp_supp' p₀ hp₀'))
                · simp only [List.map_cons, List.mem_cons] at hq₀
                  rcases hq₀ with rfl | hq₀ | hq₀'
                  · simp
                  · rw [hq₀]
                    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (hq_supp' q List.mem_cons_self))
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (hq_supp' q₀ (List.mem_cons_of_mem _ hq₀')))
          · obtain ⟨_, rfl⟩ := (auxBipartiteGraph_adj_leftAct_rightState D S k v_off).mp h1.symm
            rcases auxVert_cases next with ⟨p', rfl⟩ | ⟨k', rfl⟩ | ⟨q, rfl⟩
            · rw [leftAct_def, leftState_def] at h2
              exact (not_auxBipartiteGraph_adj_inl D S _ _ h2).elim
            · rw [leftAct_def, leftAct_def] at h2
              exact (not_auxBipartiteGraph_adj_inl D S _ _ h2).elim
            · obtain ⟨_, rfl⟩ := (auxBipartiteGraph_adj_leftAct_rightState D S k q).mp h2
              rw [Walk.isPath_def] at hw_path'
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hw_path'
              exact (hw_path'.1 (Or.inr (Walk.start_mem_support rest))).elim
          · exact (not_auxBipartiteGraph_adj_rightState D S v_off j h1).elim
    exact hmain (rightState v_off) (rightState v) w rfl rfl hlen hw_path hw_ne hw_alt

/-- Equivalence between `SimpleGraph.Walk.IsPath`-based alternating walks and step-list
alternating paths in `auxBipartiteGraph D S`. -/
theorem exists_isBackupAlternatingWalk_iff_exists_isBackupAlternatingPath
    {D : Digraph V} {S : Finset V} (M₀ : (auxBipartiteGraph D S).Subgraph)
    (v_off v : V) :
    (∃ w : (auxBipartiteGraph D S).Walk (rightState v_off) (rightState v),
      IsBackupAlternatingWalk D S M₀ v_off v w) ↔
    (∃ steps : List (V × V), IsBackupAlternatingPath D S M₀ v_off v steps) := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨steps, hpath, -⟩ := exists_isBackupAlternatingPath_of_walk w rfl hw
    exact ⟨steps, hpath⟩
  · rintro ⟨steps, hpath⟩
    obtain ⟨w, hw, -⟩ := exists_walk_of_isBackupAlternatingPath hpath
    exact ⟨w, hw⟩

section Theorem1Walk
variable [Fintype V] [DecidableEq V]

/-- **Theorem 1 (``, `SimpleGraph.Walk.IsPath`
form)**: under the hypotheses of `theorem1_dfrBackup_iff_alternatingPath`, `v ≠ v_off` is a DFR
backup for `v_off` if and only if there exist a right-covering matching `M₀` of
`auxBipartiteGraph D S` and a simple `M₀`-alternating path `w` (`w.IsPath`) from `rightState v_off`
to `rightState v`. -/
theorem theorem1_dfrBackup_iff_alternatingWalk {D : Digraph V} {K : ℕ} {S : Finset V}
    {v_off v : V} (hS : DilationFeasible D K S) (hv_off : v_off ∈ S)
    (hlost : maxMatchingCard D (S.erase v_off) < Fintype.card V)
    (hne_v : v ≠ v_off) :
    IsDFRBackup D S v_off v ↔
      ∃ (M₀ : (auxBipartiteGraph D S).Subgraph),
        M₀.IsMatching ∧ matchingEdgeCard D S M₀ = Fintype.card V ∧
        ∃ w : (auxBipartiteGraph D S).Walk (rightState v_off) (rightState v),
          IsBackupAlternatingWalk D S M₀ v_off v w := by
  rw [theorem1_dfrBackup_iff_alternatingPath hS hv_off hlost hne_v]
  refine exists_congr fun M₀ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact (exists_isBackupAlternatingWalk_iff_exists_isBackupAlternatingPath M₀ v_off v).symm

/-- **Theorem 1 (``, right-perfect matching
and `SimpleGraph.Walk.IsPath` form)**: let $S \in \mathcal{C}_K$, $v_{\mathrm{off}} \in S$, and
suppose $\mathcal{H}_b(S \setminus \{v_{\mathrm{off}}\})$ admits no right-perfect matching. Then a
node $v \neq v_{\mathrm{off}}$ is a DFR backup for $v_{\mathrm{off}}$ if and only if there exist a
right-perfect matching $M_0$ in $\mathcal{H}_b(S)$ and a simple $M_0$-alternating path `w`
(`w.IsPath`) from `rightState v_off` to `rightState v`. -/
theorem theorem1_dfrBackup_iff_alternatingWalk_of_not_rightPerfect
    {D : Digraph V} {K : ℕ} {S : Finset V} {v_off v : V}
    (hS : DilationFeasible D K S) (hv_off : v_off ∈ S)
    (hlost : ¬ ∃ M₁ : (auxBipartiteGraph D (S.erase v_off)).Subgraph,
      IsRightPerfectMatching D (S.erase v_off) M₁)
    (hne_v : v ≠ v_off) :
    IsDFRBackup D S v_off v ↔
      ∃ (M₀ : (auxBipartiteGraph D S).Subgraph),
        IsRightPerfectMatching D S M₀ ∧
        ∃ w : (auxBipartiteGraph D S).Walk (rightState v_off) (rightState v),
          IsBackupAlternatingWalk D S M₀ v_off v w := by
  rw [theorem1_dfrBackup_iff_alternatingPath_of_not_rightPerfect hS hv_off hlost hne_v]
  refine exists_congr fun M₀ ↦ and_congr_right fun _ ↦ ?_
  exact (exists_isBackupAlternatingWalk_iff_exists_isBackupAlternatingPath M₀ v_off v).symm

end Theorem1Walk

end Theorem1

/-! ### Source-SCC characterization of $\mathcal{F}(v_{\mathrm{off}})$ and Corollary 1 -/

section HittingSetEquivalence
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Source-SCC accessibility loss (`root.tex` line 443)**: if `v_off` is the unique actuator
of `S` in a source SCC `C` (`S ∩ C.finset = {v_off}`), then removing `v_off` destroys
accessibility (`¬ IsAccessible D (S.erase v_off)`). -/
theorem not_isAccessible_erase_of_unique_sourceSCC
    {D : Digraph V} {S : Finset V} {v_off : V} {C : D.SCC}
    (hsrc : IsSourceSCC D C) (huniq : S ∩ C.finset = {v_off}) :
    ¬ IsAccessible D (S.erase v_off) := by
  rw [isAccessible_iff_forall_sourceSCC]
  intro hall
  obtain ⟨s, hs⟩ := hall C hsrc
  obtain ⟨hs_erase, hsC⟩ := Finset.mem_inter.mp hs
  obtain ⟨hs_ne, hsS⟩ := Finset.mem_erase.mp hs_erase
  have hs_inter : s ∈ S ∩ C.finset := Finset.mem_inter.mpr ⟨hsS, hsC⟩
  rw [huniq, Finset.mem_singleton] at hs_inter
  exact hs_ne hs_inter

/-- **Source-SCC refinement of $\mathcal{F}(v_{\mathrm{off}})$ (Case 1, `root.tex` line 443)**:
if `v_off` is the unique actuator of `S` in a source SCC `C` (`S ∩ C.finset = {v_off}`), then
$\mathcal{F}(v_{\mathrm{off}}) = \mathcal{D}(v_{\mathrm{off}}) \cap C$. -/
theorem feasibleBackupSet_eq_dfrBackupSet_inter_of_unique_sourceSCC
    {D : Digraph V} {S : Finset V} {v_off : V} {C : D.SCC}
    (hacc : IsAccessible D S) (hsrc : IsSourceSCC D C) (huniq : S ∩ C.finset = {v_off}) :
    feasibleBackupSet D S v_off = dfrBackupSet D S v_off ∩ C.finset := by
  ext v
  rw [Finset.mem_inter, mem_feasibleBackupSet, mem_dfrBackupSet, isFeasibleBackup_def,
    isDFRBackup_def]
  constructor
  · rintro ⟨hacc', hdfr⟩
    refine ⟨hdfr, ?_⟩
    obtain ⟨w, hwC⟩ := C.finset_nonempty
    obtain ⟨s, hsS', hsw⟩ := hacc' w
    have hsC : s ∈ C.finset :=
      Digraph.SCC.mem_finset.mpr
        (hsrc.mem_carrier_of_reflTransGen (Digraph.SCC.mem_finset.mp hwC) hsw)
    rcases Finset.mem_insert.mp hsS' with rfl | hs_erase
    · exact hsC
    · exfalso
      obtain ⟨hs_ne, hsS⟩ := Finset.mem_erase.mp hs_erase
      have hs_inter : s ∈ S ∩ C.finset := Finset.mem_inter.mpr ⟨hsS, hsC⟩
      rw [huniq, Finset.mem_singleton] at hs_inter
      exact hs_ne hs_inter
  · rintro ⟨hdfr, hvC⟩
    refine ⟨?_, hdfr⟩
    rw [isAccessible_iff_forall_sourceSCC] at hacc ⊢
    intro C' hsrc'
    by_cases hCC' : C' = C
    · subst hCC'
      exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v _, hvC⟩⟩
    · obtain ⟨s, hs⟩ := hacc C' hsrc'
      obtain ⟨hsS, hsC'⟩ := Finset.mem_inter.mp hs
      have hs_ne : s ≠ v_off := by
        intro heq
        subst heq
        have hv_C : s ∈ C.finset := by
          have : s ∈ ({s} : Finset V) := Finset.mem_singleton_self s
          rw [← huniq] at this
          exact (Finset.mem_inter.mp this).2
        have h1 : D.toSCC s = C' := Digraph.SCC.mem_finset.mp hsC'
        have h2 : D.toSCC s = C := Digraph.SCC.mem_finset.mp hv_C
        exact hCC' (h1.symm.trans h2)
      exact ⟨s, Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hs_ne, hsS⟩), hsC'⟩⟩

/-- **Source-SCC refinement of $\mathcal{F}(v_{\mathrm{off}})$ (Case 2, `root.tex` line 443)**:
if `(D, S)` is accessible and `v_off` is not the unique primary actuator in any source SCC, then
$\mathcal{F}(v_{\mathrm{off}}) = \mathcal{D}(v_{\mathrm{off}})$. -/
theorem feasibleBackupSet_eq_dfrBackupSet_of_not_unique_sourceSCC
    {D : Digraph V} {S : Finset V} {v_off : V}
    (hacc : IsAccessible D S)
    (hnot : ¬ ∃ C : D.SCC, IsSourceSCC D C ∧ S ∩ C.finset = {v_off}) :
    feasibleBackupSet D S v_off = dfrBackupSet D S v_off := by
  ext v
  rw [mem_feasibleBackupSet, mem_dfrBackupSet, isFeasibleBackup_def, isDFRBackup_def]
  refine ⟨fun h ↦ h.2, fun hdfr ↦ ⟨?_, hdfr⟩⟩
  rw [isAccessible_iff_forall_sourceSCC] at hacc ⊢
  intro C hsrc
  obtain ⟨s, hs⟩ := hacc C hsrc
  obtain ⟨hsS, hsC⟩ := Finset.mem_inter.mp hs
  by_cases hsv : s = v_off
  · subst hsv
    have hne_sing : S ∩ C.finset ≠ {s} := fun heq ↦ hnot ⟨C, hsrc, heq⟩
    have hsub_sing : {s} ⊆ S ∩ C.finset :=
      Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hsS, hsC⟩)
    have hssub : {s} ⊂ S ∩ C.finset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub_sing, hne_sing.symm⟩
    obtain ⟨w, hw_inter, hw_not_sing⟩ := Finset.exists_of_ssubset hssub
    obtain ⟨hwS, hwC⟩ := Finset.mem_inter.mp hw_inter
    have hw_ne : w ≠ s := Finset.notMem_singleton.mp hw_not_sing
    exact ⟨w, Finset.mem_inter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw_ne, hwS⟩), hwC⟩⟩
  · exact ⟨s, Finset.mem_inter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hsv, hsS⟩), hsC⟩⟩

/-- Combined source-SCC formula for $\mathcal{F}(v_{\mathrm{off}})$. -/
theorem feasibleBackupSet_eq_ite {D : Digraph V} {S : Finset V} {v_off : V}
    (hacc : IsAccessible D S) :
    feasibleBackupSet D S v_off = by
      classical
      exact if h : ∃ C : D.SCC, IsSourceSCC D C ∧ S ∩ C.finset = {v_off} then
        dfrBackupSet D S v_off ∩ h.choose.finset
      else
        dfrBackupSet D S v_off := by
  classical
  split_ifs with h
  · exact feasibleBackupSet_eq_dfrBackupSet_inter_of_unique_sourceSCC
      hacc h.choose_spec.1 h.choose_spec.2
  · exact feasibleBackupSet_eq_dfrBackupSet_of_not_unique_sourceSCC hacc h

/-- The set family $\{\mathcal{F}(v) \mid v \in S\}$ of feasible backup position sets for
Problem `P2`. -/
noncomputable def feasibleBackupFamily (A : Matrix V V ℝ) (S : Finset V) : Set (Set V) :=
  (fun v : V ↦ (feasibleBackupSet (stateDigraph A) S v : Set V)) '' (S : Set V)

/-- Definitional unfolding of `feasibleBackupFamily`. -/
lemma feasibleBackupFamily_def (A : Matrix V V ℝ) (S : Finset V) :
    feasibleBackupFamily A S =
      (fun v : V ↦ (feasibleBackupSet (stateDigraph A) S v : Set V)) '' (S : Set V) := by
  unfold feasibleBackupFamily; rfl

/-- **Corollary 1 (``, finset form)**:
a backup set $\mathcal{B} \subseteq V$ is feasible for Problem `P2` if and only if for every
$v \in S$ there exists $b_v \in \mathcal{B}$ with $b_v \in \mathcal{F}(v)$. -/
theorem isFeasibleP2_iff_forall_mem_feasibleBackupSet (A : Matrix V V ℝ) (S ℬ : Finset V) :
    IsFeasibleP2 A S ℬ ↔
      ∀ v ∈ S, ∃ b ∈ ℬ, b ∈ feasibleBackupSet (stateDigraph A) S v := by
  simp only [isFeasibleP2_def, mem_feasibleBackupSet, isFeasibleBackup_def,
    isStructurallyControllable_actuatorMatrix_iff]

/-- **Corollary 1 (``, Eq. `(9)` finset optimality)**:
$\mathcal{B} \subseteq V$ is an optimal solution to Problem `P2` if and only if
$\forall v \in S, \exists b \in \mathcal{B}, b \in \mathcal{F}(v)$ and $\mathcal{B}$ has minimum
cardinality among all such sets. -/
theorem isOptimalP2_iff_min_forall_mem_feasibleBackupSet (A : Matrix V V ℝ) (S ℬ : Finset V) :
    IsOptimalP2 A S ℬ ↔
      (∀ v ∈ S, ∃ b ∈ ℬ, b ∈ feasibleBackupSet (stateDigraph A) S v) ∧
      ∀ ℬ' : Finset V,
        (∀ v ∈ S, ∃ b ∈ ℬ', b ∈ feasibleBackupSet (stateDigraph A) S v) → ℬ.card ≤ ℬ'.card := by
  simp only [isOptimalP2_def, isFeasibleP2_iff_forall_mem_feasibleBackupSet]

/-- **Corollary 1 (``, hypergraph hitting-set form)**:
$\mathcal{B} \subseteq V$ is feasible for Problem `P2` if and only if $\mathcal{B}$ is a
hitting set (`Set.IsHittingSet`) of the family $\{\mathcal{F}(v) \mid v \in S\}$. -/
theorem isFeasibleP2_iff_isHittingSet (A : Matrix V V ℝ) (S ℬ : Finset V) :
    IsFeasibleP2 A S ℬ ↔ Set.IsHittingSet (feasibleBackupFamily A S) (ℬ : Set V) := by
  rw [isFeasibleP2_iff_forall_mem_feasibleBackupSet, Set.isHittingSet_iff]
  simp only [feasibleBackupFamily_def, Set.mem_image, Finset.mem_coe, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h v hvS
    obtain ⟨b, hbℬ, hbF⟩ := h v hvS
    exact ⟨b, Finset.mem_coe.mpr hbF, Finset.mem_coe.mpr hbℬ⟩
  · intro h v hvS
    obtain ⟨b, hbF, hbℬ⟩ := h v hvS
    exact ⟨b, Finset.mem_coe.mp hbℬ, Finset.mem_coe.mp hbF⟩

/-- **Corollary 1 (``, optimality equivalence)**:
$\mathcal{B} \subseteq V$ is an optimal solution to Problem `P2` if and only if $\mathcal{B}$ is a
minimum-cardinality hitting set of $\{\mathcal{F}(v) \mid v \in S\}$. -/
theorem isOptimalP2_iff_minHittingSet (A : Matrix V V ℝ) (S ℬ : Finset V) :
    IsOptimalP2 A S ℬ ↔
      Set.IsHittingSet (feasibleBackupFamily A S) (ℬ : Set V) ∧
      ∀ ℬ' : Finset V,
        Set.IsHittingSet (feasibleBackupFamily A S) (ℬ' : Set V) → ℬ.card ≤ ℬ'.card := by
  simp only [isOptimalP2_def, isFeasibleP2_iff_isHittingSet]

end HittingSetEquivalence

end Papers.arxiv_2104_01850
