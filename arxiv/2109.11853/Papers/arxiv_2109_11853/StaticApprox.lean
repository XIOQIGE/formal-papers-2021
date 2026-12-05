module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Morteza Monemizadeh, Yu
   Zhong, "$k$-Center Clustering with Outliers in the Sliding-Window Model", arXiv:2109.11853,
   https://arxiv.org/abs/2109.11853. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11853.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Static Constant-Factor Approximation Algorithms for $k$-Center with Outliers

Implements and verifies the greedy disk-covering decision algorithms used as a subroutine in
`HandleArrival` (Algorithm 2, Step 2 of `arXiv:2109.11853`, `main.tex:614-618`):

* **Ambient-center 4-approximation** (`greedyFourApproxDecision`): picks centers strictly inside
  the input set `Q` using heavy balls of radius `2 r` and expanded balls of radius `4 r`, yielding
  a `4`-approximation relative to the ambient-space optimum `opt_{k,z}(Q)` in every metric space.
* **Discrete-center 3-approximation** (`charikarThreeApproxDecision`, Charikar–Khuller–Mount–
  Narasimhan, SODA 2001): uses heavy balls of radius `r` and expanded balls of radius `3 r`,
  yielding a `3`-approximation relative to the discrete-center optimum.
* **Discrepancy witness** (`counterexample_charikar_discrete_vs_ambient`): proves that the
  discrete `r`/`3r` greedy step can return `none` even when the ambient-space optimum is at most
  `r`, illustrating why `main.tex:617` allows substituting any constant-factor approximation.

## Main definitions

* `Papers.arxiv_2109_11853.greedyCoverDecision`: generic `(rHeavy, rExpand)` greedy decision
  algorithm.
* `Papers.arxiv_2109_11853.greedyFourApproxDecision`: ambient-center `4`-approximation decision
  algorithm.
* `Papers.arxiv_2109_11853.charikarThreeApproxDecision`: discrete-center `3`-approximation
  decision algorithm.
* `Papers.arxiv_2109_11853.StrictDecisionOracle`: interface for the constant-factor static
  decision test invoked by `HandleArrival`.

## Main results

* `greedyFourApproxDecision_sound`, `greedyFourApproxDecision_complete_of_lt`: soundness and
  completeness of the ambient `4`-approximation in arbitrary metric spaces.
* `charikarThreeApproxDecision_complete_discrete`: completeness of Charikar et al.'s
  `3`-approximation for discrete centers.
* `counterexample_charikar_discrete_vs_ambient`: concrete 7-point counterexample in `ℝ`.
-/

public section

namespace Papers.arxiv_2109_11853

/-! ### Generic greedy disk-covering decision algorithm -/

/-- Points in `U` within distance `r` of `c`. -/
noncomputable def uncoveredBall {X : Type*} [PseudoMetricSpace X]
    (U : Finset (TimedPoint X)) (c : X) (r : ℝ) : Finset (TimedPoint X) := by
  classical
  exact U.filter fun y ↦ dist c y.point ≤ r

/-- Membership in `uncoveredBall`. -/
theorem mem_uncoveredBall {X : Type*} [PseudoMetricSpace X]
    {U : Finset (TimedPoint X)} {c : X} {r : ℝ} {y : TimedPoint X} :
    y ∈ uncoveredBall U c r ↔ y ∈ U ∧ dist c y.point ≤ r := by
  classical
  simp [uncoveredBall]

/-- One greedy selection step: if `Q` and `U` are nonempty, pick `x ∈ Q` maximizing
`|uncoveredBall U x.point rHeavy|`, insert `x.point` into `C`, and remove
`uncoveredBall U x.point rExpand` from `U`. -/
noncomputable def greedyCoverStep {X : Type*} [PseudoMetricSpace X]
    (Q : Finset (TimedPoint X)) (rHeavy rExpand : ℝ)
    (state : Finset X × Finset (TimedPoint X)) : Finset X × Finset (TimedPoint X) := by
  classical
  let C := state.1
  let U := state.2
  exact if hQU : Q.Nonempty ∧ U.Nonempty then
    let hex := Finset.exists_max_image Q (fun x ↦ (uncoveredBall U x.point rHeavy).card) hQU.1
    let x := hex.choose
    (insert x.point C, U.filter fun y ↦ rExpand < dist x.point y.point)
  else
    (C, U)

/-- Run `m` rounds of `greedyCoverStep` starting from `(∅, Q)`. -/
noncomputable def greedyCoverLoop {X : Type*} [PseudoMetricSpace X]
    (Q : Finset (TimedPoint X)) (rHeavy rExpand : ℝ) :
    ℕ → Finset X × Finset (TimedPoint X)
  | 0 => (∅, Q)
  | m + 1 => greedyCoverStep Q rHeavy rExpand (greedyCoverLoop Q rHeavy rExpand m)

/-- Generic greedy disk-covering decision algorithm: returns `some C` if at most `z` points remain
uncovered after `k` greedy rounds, and `none` otherwise. -/
noncomputable def greedyCoverDecision {X : Type*} [PseudoMetricSpace X]
    (Q : Finset (TimedPoint X)) (rHeavy rExpand : ℝ) (k z : ℕ) : Option (Finset X) :=
  let res := greedyCoverLoop Q rHeavy rExpand k
  if res.2.card ≤ z then some res.1 else none

private theorem greedyCoverLoop_invariants {X : Type*} [PseudoMetricSpace X]
    (Q : Finset (TimedPoint X)) (rHeavy rExpand : ℝ) (m : ℕ) :
    let res := greedyCoverLoop Q rHeavy rExpand m
    res.1.card ≤ m ∧
      (∀ c ∈ res.1, ∃ q ∈ Q, q.point = c) ∧
      res.2 ⊆ Q ∧
      (∀ p ∈ Q, p ∉ res.2 → ∃ c ∈ res.1, dist p.point c ≤ rExpand) := by
  classical
  induction m with
  | zero =>
    refine ⟨le_rfl, fun _ h ↦ absurd h (Finset.notMem_empty _), Finset.Subset.rfl, ?_⟩
    intro p hp hnot
    exact absurd hp hnot
  | succ m ih =>
    obtain ⟨hcard, hmemQ, hsubQ, hcov⟩ := ih
    simp only [greedyCoverLoop, greedyCoverStep]
    split_ifs with hQU
    · set hex := Finset.exists_max_image Q
        (fun x ↦ (uncoveredBall (greedyCoverLoop Q rHeavy rExpand m).2 x.point rHeavy).card) hQU.1
      set x := hex.choose
      have hxQ : x ∈ Q := hex.choose_spec.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard)
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc'
        · exact ⟨x, hxQ, rfl⟩
        · exact hmemQ c hc'
      · exact (Finset.filter_subset _ _).trans hsubQ
      · intro p hp hnot
        by_cases hpU : p ∈ (greedyCoverLoop Q rHeavy rExpand m).2
        · have hle : dist x.point p.point ≤ rExpand := by
            by_contra hgt
            push Not at hgt
            exact hnot (Finset.mem_filter.2 ⟨hpU, hgt⟩)
          refine ⟨x.point, Finset.mem_insert_self _ _, ?_⟩
          rwa [dist_comm]
        · obtain ⟨c, hcC, hpc⟩ := hcov p hp hpU
          exact ⟨c, Finset.mem_insert_of_mem hcC, hpc⟩
    · exact ⟨hcard.trans (Nat.le_succ m), hmemQ, hsubQ, hcov⟩

/-- Soundness of `greedyCoverDecision`: whenever it returns `some C`, `C` has at most `k` centers
(all from `Q`) and covers `Q` within radius `rExpand` with at most `z` outliers. -/
theorem greedyCoverDecision_sound {X : Type*} [PseudoMetricSpace X]
    {Q : Finset (TimedPoint X)} {rHeavy rExpand : ℝ} {k z : ℕ} {C : Finset X}
    (hr : 0 ≤ rExpand) (h : greedyCoverDecision Q rHeavy rExpand k z = some C) :
    IsValidKCenterSolution k z Q C rExpand ∧ ∀ c ∈ C, ∃ q ∈ Q, q.point = c := by
  simp only [greedyCoverDecision] at h
  split_ifs at h with hle
  injection h with hC
  subst hC
  obtain ⟨hcard, hmemQ, hsubQ, hcov⟩ := greedyCoverLoop_invariants Q rHeavy rExpand k
  exact ⟨⟨hr, hcard, coversWithOutliers_iff.2
    ⟨(greedyCoverLoop Q rHeavy rExpand k).2, hsubQ, hle, hcov⟩⟩, hmemQ⟩

/-- Unified charging invariant for greedy disk-covering: if `Q` is covered (except at most `z`
outliers) by `k` subsets `O j ⊆ Q` such that each nonempty `O j ∩ U` lies inside some heavy ball
of radius `rHeavy`, and any heavy ball intersecting `O j` has its expanded `rExpand`-ball contain
all of `O j`, then `greedyCoverDecision` succeeds (`≤ z` uncovered points remain). -/
theorem greedyCoverDecision_complete_of_covering {X : Type*} [PseudoMetricSpace X]
    {Q : Finset (TimedPoint X)} {rHeavy rExpand : ℝ} {k z : ℕ}
    (hr : rHeavy ≤ rExpand) (O : Fin k → Finset (TimedPoint X))
    (hO_out : ∃ Out : Finset (TimedPoint X), Out ⊆ Q ∧ Out.card ≤ z ∧
      ∀ p ∈ Q, p ∉ Out → ∃ j : Fin k, p ∈ O j)
    (hO_heavy : ∀ (j : Fin k) (U : Finset (TimedPoint X)), U ⊆ Q →
      (∃ p ∈ U, p ∈ O j) → ∃ x ∈ Q, ∀ w ∈ U, w ∈ O j → dist x.point w.point ≤ rHeavy)
    (hO_expand : ∀ (j : Fin k) (x : TimedPoint X), x ∈ Q →
      (∃ y ∈ O j, dist x.point y.point ≤ rHeavy) →
      ∀ w ∈ O j, dist x.point w.point ≤ rExpand) :
    (greedyCoverDecision Q rHeavy rExpand k z).isSome := by
  classical
  -- Maintain a set `A ⊆ Finset.univ` of "alive" optimal clusters with `|A| ≤ k - m` and
  -- `|U_m \ ⋃_{j ∈ A} O j| ≤ z`.
  have hinv : ∀ m ≤ k, ∃ A : Finset (Fin k), A.card ≤ k - m ∧
      ((greedyCoverLoop Q rHeavy rExpand m).2.filter fun p ↦ ∀ j ∈ A, p ∉ O j).card ≤ z := by
    intro m hm
    induction m with
    | zero =>
      obtain ⟨Out, -, hOut_card, hOut_cov⟩ := hO_out
      refine ⟨Finset.univ, by simp, ?_⟩
      have hsub : ((greedyCoverLoop Q rHeavy rExpand 0).2.filter
          fun p ↦ ∀ j ∈ (Finset.univ : Finset (Fin k)), p ∉ O j) ⊆ Out := by
        intro p hp
        simp only [greedyCoverLoop, Finset.mem_filter, Finset.mem_univ, forall_const] at hp
        by_contra hpOut
        obtain ⟨j, hj⟩ := hOut_cov p hp.1 hpOut
        exact hp.2 j hj
      exact (Finset.card_le_card hsub).trans hOut_card
    | succ m ih =>
      obtain ⟨A, hA_card, hrem_card⟩ := ih (Nat.le_of_succ_le hm)
      set U := (greedyCoverLoop Q rHeavy rExpand m).2
      have hU_sub : U ⊆ Q := (greedyCoverLoop_invariants Q rHeavy rExpand m).2.2.1
      simp only [greedyCoverLoop, greedyCoverStep]
      split_ifs with hQU
      · set hex := Finset.exists_max_image Q
          (fun x ↦ (uncoveredBall U x.point rHeavy).card) hQU.1
        set x := hex.choose
        have hxQ : x ∈ Q := hex.choose_spec.1
        have hx_max : ∀ q ∈ Q, (uncoveredBall U q.point rHeavy).card ≤
            (uncoveredBall U x.point rHeavy).card := hex.choose_spec.2
        set U' := U.filter fun y ↦ rExpand < dist x.point y.point
        let Gx := uncoveredBall U x.point rHeavy
        let Ex := uncoveredBall U x.point rExpand
        have hGx_sub_Ex : Gx ⊆ Ex := by
          intro y hy
          rw [mem_uncoveredBall] at hy ⊢
          exact ⟨hy.1, hy.2.trans hr⟩
        -- Check whether `Gx` intersects some alive cluster `O j`.
        by_cases hhit : ∃ j ∈ A, ∃ y ∈ U, y ∈ O j ∧ dist x.point y.point ≤ rHeavy
        · let K := A.filter fun j ↦ ∃ y ∈ U, y ∈ O j ∧ dist x.point y.point ≤ rHeavy
          have hK_ne : K.Nonempty := by
            obtain ⟨j, hjA, hy⟩ := hhit
            exact ⟨j, Finset.mem_filter.2 ⟨hjA, hy⟩⟩
          let A' := A \ K
          have hA'_card : A'.card ≤ k - (m + 1) := by
            have hK_sub : K ⊆ A := Finset.filter_subset _ A
            have hK_pos : 1 ≤ K.card := Finset.card_pos.2 hK_ne
            have hdiff : A'.card = A.card - K.card := Finset.card_sdiff_of_subset hK_sub
            omega
          refine ⟨A', hA'_card, ?_⟩
          -- Every point in `U'` outside `⋃_{j ∈ A'} O j` was already in `U` outside
          -- `⋃_{j ∈ A} O j`.
          have hsub_rem : (U'.filter fun p ↦ ∀ j ∈ A', p ∉ O j) ⊆
              (U.filter fun p ↦ ∀ j ∈ A, p ∉ O j) := by
            intro p hp
            rw [Finset.mem_filter] at hp
            have hpU : p ∈ U := (Finset.mem_filter.1 hp.1).1
            have hp_far : rExpand < dist x.point p.point := (Finset.mem_filter.1 hp.1).2
            refine Finset.mem_filter.2 ⟨hpU, fun j hjA hpO ↦ ?_⟩
            by_cases hjK : j ∈ K
            · obtain ⟨y, -, hyO, hxy⟩ := (Finset.mem_filter.1 hjK).2
              have hle := hO_expand j x hxQ ⟨y, hyO, hxy⟩ p hpO
              linarith
            · exact hp.2 j (Finset.mem_sdiff.2 ⟨hjA, hjK⟩) hpO
          exact (Finset.card_le_card hsub_rem).trans hrem_card
        · -- `Gx` intersects NO alive cluster `O j` in `U`.
          push Not at hhit
          by_cases hA_empty : A = ∅
          · refine ⟨∅, by simp, ?_⟩
            have hsub_rem : (U'.filter fun p ↦ ∀ j ∈ (∅ : Finset (Fin k)), p ∉ O j) ⊆
                (U.filter fun p ↦ ∀ j ∈ A, p ∉ O j) := by
              intro p hp
              rw [Finset.mem_filter] at hp ⊢
              exact ⟨(Finset.mem_filter.1 hp.1).1, by simp [hA_empty]⟩
            exact (Finset.card_le_card hsub_rem).trans hrem_card
          · obtain ⟨j₀, hj₀A⟩ := Finset.nonempty_iff_ne_empty.2 hA_empty
            let A' := A.erase j₀
            have hA'_card : A'.card ≤ k - (m + 1) := by
              have hpos : 1 ≤ A.card := Finset.card_pos.2 ⟨j₀, hj₀A⟩
              rw [Finset.card_erase_of_mem hj₀A]
              omega
            refine ⟨A', hA'_card, ?_⟩
            -- `Gx` lies inside `R := U.filter (fun p ↦ ∀ j ∈ A, p ∉ O j)`!
            let R := U.filter fun p ↦ ∀ j ∈ A, p ∉ O j
            let R' := U'.filter fun p ↦ ∀ j ∈ A', p ∉ O j
            let S₀ := U.filter fun p ↦ p ∈ O j₀ ∧ ∀ j ∈ A', p ∉ O j
            have hGx_sub_R : Gx ⊆ R := by
              intro p hp
              rw [mem_uncoveredBall] at hp
              refine Finset.mem_filter.2 ⟨hp.1, fun j hjA hpO ↦ ?_⟩
              have hgt := hhit j hjA p hp.1 hpO
              linarith [hp.2]
            have hR_disj_S₀ : Disjoint R S₀ := by
              rw [Finset.disjoint_left]
              intro p hpR hpS₀
              exact (Finset.mem_filter.1 hpR).2 j₀ hj₀A (Finset.mem_filter.1 hpS₀).2.1
            have hR'_sub : R' ⊆ (R \ Gx) ∪ S₀ := by
              intro p hp
              rw [Finset.mem_filter] at hp
              have hpU : p ∈ U := (Finset.mem_filter.1 hp.1).1
              have hp_far : rExpand < dist x.point p.point := (Finset.mem_filter.1 hp.1).2
              have hp_not_Gx : p ∉ Gx := by
                intro hpGx
                have hle := (mem_uncoveredBall.1 hpGx).2.trans hr
                linarith
              by_cases hpj₀ : p ∈ O j₀
              · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpU, hpj₀, hp.2⟩)
              · refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨?_, hp_not_Gx⟩)
                refine Finset.mem_filter.2 ⟨hpU, fun j hjA ↦ ?_⟩
                by_cases hjj₀ : j = j₀
                · rwa [hjj₀]
                · exact hp.2 j (Finset.mem_erase.2 ⟨hjj₀, hjA⟩)
            have hS₀_le_Gx : S₀.card ≤ Gx.card := by
              by_cases hne : ∃ p ∈ U, p ∈ O j₀
              · obtain ⟨q, hqQ, hq_cov⟩ := hO_heavy j₀ U hU_sub hne
                have hS₀_sub_Gq : S₀ ⊆ uncoveredBall U q.point rHeavy := by
                  intro p hp
                  rw [Finset.mem_filter] at hp
                  exact mem_uncoveredBall.2 ⟨hp.1, hq_cov p hp.1 hp.2.1⟩
                exact (Finset.card_le_card hS₀_sub_Gq).trans (hx_max q hqQ)
              · push Not at hne
                have hS₀_empty : S₀ = ∅ := by
                  ext p
                  simp only [S₀, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro hpU hpO
                  exact absurd hpO (hne p hpU)
                simp [hS₀_empty]
            have hcard_R' : R'.card ≤ (R \ Gx).card + S₀.card :=
              (Finset.card_le_card hR'_sub).trans (Finset.card_union_le _ _)
            have hcard_sdiff : (R \ Gx).card + Gx.card = R.card :=
              Finset.card_sdiff_add_card_eq_card hGx_sub_R
            change R'.card ≤ z
            change R.card ≤ z at hrem_card
            omega
      · -- Either `Q = ∅` or `U = ∅`; in both cases `U = ∅`, so `card = 0 ≤ z`.
        have hU_empty : U = ∅ := by
          by_contra hUne
          have hUne' : U.Nonempty := Finset.nonempty_iff_ne_empty.2 hUne
          exact hQU ⟨hUne'.mono hU_sub, hUne'⟩
        refine ⟨∅, Nat.zero_le _, ?_⟩
        simp [U, hU_empty]
  obtain ⟨A, hA_card, hrem⟩ := hinv k le_rfl
  have hA_empty : A = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (by simpa using hA_card))
  have hcard_le : (greedyCoverLoop Q rHeavy rExpand k).2.card ≤ z := by
    simpa [hA_empty] using hrem
  simp [greedyCoverDecision, hcard_le]

/-! ### Ambient-center 4-approximation -/

/-- Ambient-center `4`-approximation decision algorithm for $k$-center with `z` outliers:
runs `greedyCoverDecision` with heavy-ball radius `2 * r` and expanded-ball radius `4 * r`. -/
noncomputable def greedyFourApproxDecision {X : Type*} [PseudoMetricSpace X]
    (Q : Finset (TimedPoint X)) (r : ℝ) (k z : ℕ) : Option (Finset X) :=
  greedyCoverDecision Q (2 * r) (4 * r) k z

/-- Soundness of `greedyFourApproxDecision`. -/
theorem greedyFourApproxDecision_sound {X : Type*} [PseudoMetricSpace X]
    {Q : Finset (TimedPoint X)} {r : ℝ} {k z : ℕ} {C : Finset X}
    (hr : 0 ≤ r) (h : greedyFourApproxDecision Q r k z = some C) :
    IsValidKCenterSolution k z Q C (4 * r) ∧ ∀ c ∈ C, ∃ q ∈ Q, q.point = c :=
  greedyCoverDecision_sound (by linarith) h

/-- Completeness of `greedyFourApproxDecision`: whenever `Q` admits a valid ambient-center
`(k, z)`-solution of radius `r`, `greedyFourApproxDecision Q r k z` succeeds. -/
theorem greedyFourApproxDecision_complete_of_sol {X : Type*} [PseudoMetricSpace X]
    {Q : Finset (TimedPoint X)} {C_opt : Finset X} {r : ℝ} {k z : ℕ}
    (hsol : IsValidKCenterSolution k z Q C_opt r) :
    (greedyFourApproxDecision Q r k z).isSome := by
  classical
  have hr : 0 ≤ r := hsol.radius_nonneg
  have hCk : C_opt.card ≤ k := hsol.card_le
  obtain ⟨O_out, hO_sub, hOz, hcov⟩ := coversWithOutliers_iff.1 hsol.covers
  let L : List X := C_opt.toList
  have hL_len : L.length ≤ k := by simpa [L] using hCk
  let O : Fin k → Finset (TimedPoint X) := fun j ↦
    if hj : j.1 < L.length then Q.filter fun p ↦ dist p.point L[j.1] ≤ r else ∅
  refine greedyCoverDecision_complete_of_covering (by linarith) O ?_ ?_ ?_
  · refine ⟨O_out, hO_sub, hOz, fun p hp hpO ↦ ?_⟩
    obtain ⟨c, hcC, hpc⟩ := hcov p hp hpO
    have hcL : c ∈ L := Finset.mem_toList.2 hcC
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hcL
    refine ⟨⟨idx, lt_of_lt_of_le hidx hL_len⟩, ?_⟩
    simp only [O, hidx, ↓reduceDIte, Finset.mem_filter, hget]
    exact ⟨hp, hpc⟩
  · intro j U hU_sub ⟨p, hpU, hpO⟩
    refine ⟨p, hU_sub hpU, fun w _ hwO ↦ ?_⟩
    by_cases hj : j.1 < L.length
    · simp only [O, hj, ↓reduceDIte, Finset.mem_filter] at hpO hwO
      calc dist p.point w.point ≤ dist p.point L[j.1] + dist L[j.1] w.point := dist_triangle _ _ _
        _ = dist p.point L[j.1] + dist w.point L[j.1] := by rw [dist_comm L[j.1]]
        _ ≤ r + r := add_le_add hpO.2 hwO.2
        _ = 2 * r := by ring
    · simp [O, hj] at hpO
  · intro j x _ ⟨y, hyO, hxy⟩ w hwO
    by_cases hj : j.1 < L.length
    · simp only [O, hj, ↓reduceDIte, Finset.mem_filter] at hyO hwO
      calc dist x.point w.point
          ≤ dist x.point y.point + dist y.point w.point := dist_triangle _ _ _
        _ ≤ dist x.point y.point + (dist y.point L[j.1] + dist L[j.1] w.point) :=
            add_le_add le_rfl (dist_triangle _ _ _)
        _ = dist x.point y.point + (dist y.point L[j.1] + dist w.point L[j.1]) := by
            rw [dist_comm L[j.1]]
        _ ≤ 2 * r + (r + r) := add_le_add hxy (add_le_add hyO.2 hwO.2)
        _ = 4 * r := by ring
    · simp [O, hj] at hyO

/-- In any metric space (without requiring properness or completeness), if `optRadius k z Q < r`,
then `greedyFourApproxDecision Q r k z` succeeds. -/
theorem greedyFourApproxDecision_complete_of_lt {X : Type*} [PseudoMetricSpace X]
    {Q : Finset (TimedPoint X)} {r : ℝ} {k z : ℕ}
    (hkz : 0 < k ∨ Q.card ≤ z) (hlt : optRadius k z Q < r) :
    (greedyFourApproxDecision Q r k z).isSome := by
  obtain ⟨_, _, hsol, hr'lt⟩ := exists_validKCenterSolution_lt hkz hlt
  exact greedyFourApproxDecision_complete_of_sol (hsol.mono_radius hr'lt.le)

/-- Contrapositive form: if `greedyFourApproxDecision Q r k z = none`, then
`r ≤ optRadius k z Q`. -/
theorem le_optRadius_of_greedyFourApproxDecision_eq_none {X : Type*} [PseudoMetricSpace X]
    {Q : Finset (TimedPoint X)} {r : ℝ} {k z : ℕ}
    (hkz : 0 < k ∨ Q.card ≤ z) (hnone : greedyFourApproxDecision Q r k z = none) :
    r ≤ optRadius k z Q := by
  by_contra hlt
  push Not at hlt
  have hsome := greedyFourApproxDecision_complete_of_lt hkz hlt
  simp [hnone] at hsome

/-- In a proper metric space (e.g. any complete doubling space), if `greedyFourApproxDecision`
returns `none`, then strictly `r < optRadius k z Q`. -/
theorem lt_optRadius_of_greedyFourApproxDecision_eq_none_of_proper {X : Type*}
    [MetricSpace X] [ProperSpace X] {Q : Finset (TimedPoint X)} {r : ℝ} {k z : ℕ}
    (hk : 0 < k) (hnone : greedyFourApproxDecision Q r k z = none) :
    r < optRadius k z Q := by
  by_contra hle
  push Not at hle
  obtain ⟨_, hsol⟩ := exists_optimal_cover_of_proper (k := k) (z := z) Q hk
  have hsome := greedyFourApproxDecision_complete_of_sol (hsol.mono_radius hle)
  simp [hnone] at hsome

/-! ### Discrete-center 3-approximation (Charikar et al. 2001) -/

/-- Charikar–Khuller–Mount–Narasimhan (SODA 2001) greedy `3`-approximation decision algorithm for
discrete $k$-center with `z` outliers (`main.tex:614-616`): uses heavy balls of radius `r` and
expanded balls of radius `3 * r`. -/
noncomputable def charikarThreeApproxDecision {X : Type*} [PseudoMetricSpace X]
    (Q : Finset (TimedPoint X)) (r : ℝ) (k z : ℕ) : Option (Finset X) :=
  greedyCoverDecision Q r (3 * r) k z

/-- Soundness of `charikarThreeApproxDecision`. -/
theorem charikarThreeApproxDecision_sound {X : Type*} [PseudoMetricSpace X]
    {Q : Finset (TimedPoint X)} {r : ℝ} {k z : ℕ} {C : Finset X}
    (hr : 0 ≤ r) (h : charikarThreeApproxDecision Q r k z = some C) :
    IsValidKCenterSolution k z Q C (3 * r) ∧ ∀ c ∈ C, ∃ q ∈ Q, q.point = c :=
  greedyCoverDecision_sound (by linarith) h

/-- Completeness of `charikarThreeApproxDecision` for discrete centers (centers drawn from `Q`). -/
theorem charikarThreeApproxDecision_complete_discrete {X : Type*} [PseudoMetricSpace X]
    {Q : Finset (TimedPoint X)} {C_opt : Finset X} {r : ℝ} {k z : ℕ}
    (hsol : IsValidKCenterSolution k z Q C_opt r)
    (hdisc : ∀ c ∈ C_opt, ∃ q ∈ Q, q.point = c) :
    (charikarThreeApproxDecision Q r k z).isSome := by
  classical
  have hr : 0 ≤ r := hsol.radius_nonneg
  have hCk : C_opt.card ≤ k := hsol.card_le
  obtain ⟨O_out, hO_sub, hOz, hcov⟩ := coversWithOutliers_iff.1 hsol.covers
  let L : List X := C_opt.toList
  have hL_len : L.length ≤ k := by simpa [L] using hCk
  let O : Fin k → Finset (TimedPoint X) := fun j ↦
    if hj : j.1 < L.length then Q.filter fun p ↦ dist p.point L[j.1] ≤ r else ∅
  refine greedyCoverDecision_complete_of_covering (by linarith) O ?_ ?_ ?_
  · refine ⟨O_out, hO_sub, hOz, fun p hp hpO ↦ ?_⟩
    · obtain ⟨c, hcC, hpc⟩ := hcov p hp hpO
      have hcL : c ∈ L := Finset.mem_toList.2 hcC
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hcL
      refine ⟨⟨idx, lt_of_lt_of_le hidx hL_len⟩, ?_⟩
      simp only [O, hidx, ↓reduceDIte, Finset.mem_filter, hget]
      exact ⟨hp, hpc⟩
  · intro j U _ ⟨p, _, hpO⟩
    by_cases hj : j.1 < L.length
    · have hcC : L[j.1] ∈ C_opt := Finset.mem_toList.1 (List.getElem_mem hj)
      obtain ⟨q, hqQ, hq_eq⟩ := hdisc L[j.1] hcC
      refine ⟨q, hqQ, fun w _ hwO ↦ ?_⟩
      simp only [O, hj, ↓reduceDIte, Finset.mem_filter] at hwO
      rw [hq_eq, dist_comm]
      exact hwO.2
    · simp [O, hj] at hpO
  · intro j x _ ⟨y, hyO, hxy⟩ w hwO
    by_cases hj : j.1 < L.length
    · simp only [O, hj, ↓reduceDIte, Finset.mem_filter] at hyO hwO
      calc dist x.point w.point
          ≤ dist x.point y.point + dist y.point w.point := dist_triangle _ _ _
        _ ≤ dist x.point y.point + (dist y.point L[j.1] + dist L[j.1] w.point) :=
            add_le_add le_rfl (dist_triangle _ _ _)
        _ = dist x.point y.point + (dist y.point L[j.1] + dist w.point L[j.1]) := by
            rw [dist_comm L[j.1]]
        _ ≤ r + (r + r) := add_le_add hxy (add_le_add hyO.2 hwO.2)
        _ = 3 * r := by ring
    · simp [O, hj] at hyO

/-! ### Strict decision oracle interface for `HandleArrival` -/

/-- A constant-factor static decision oracle at scale `ρ`:
* If it returns `some C`, then `C` is a valid `(k, z)`-center solution of radius `2 * c₀ * ρ`
  with all centers drawn from `Q`.
* If it returns `none`, then strictly `2 * ρ < optRadius k z Q`. -/
structure StrictDecisionOracle (X : Type*) [PseudoMetricSpace X] (k z : ℕ) (ρ c₀ : ℝ) where
  /-- Approximation factor is at least `1`. -/
  c₀_ge_one : 1 ≤ c₀
  /-- Decision subroutine returning up to `k` centers of radius `2 * c₀ * ρ`, or `none`. -/
  decide : Finset (TimedPoint X) → Option (Finset X)
  /-- Soundness of returned centers. -/
  sound : ∀ Q C, decide Q = some C →
    IsValidKCenterSolution k z Q C (2 * c₀ * ρ) ∧ ∀ c ∈ C, ∃ q ∈ Q, q.point = c
  /-- Strict lower bound when the test fails. -/
  complete : ∀ Q, decide Q = none → 2 * ρ < optRadius k z Q

/-- Unconditional ambient-center `StrictDecisionOracle` valid in EVERY metric space `X` (without
requiring completeness or properness), obtained by invoking `greedyFourApproxDecision` at radius
`5 / 2 * ρ` (giving `c₀ = 5`, so `2 * c₀ * ρ = 10 * ρ`, and failure implies
`2 * ρ < 5 / 2 * ρ ≤ optRadius k z Q`). -/
noncomputable def ambientFiveOracle {X : Type*} [PseudoMetricSpace X]
    (k z : ℕ) (hk : 0 < k) {ρ : ℝ} (hρ : 0 < ρ) : StrictDecisionOracle X k z ρ 5 where
  c₀_ge_one := by norm_num
  decide Q := greedyFourApproxDecision Q (5 / 2 * ρ) k z
  sound Q C h := by
    have hsound := greedyFourApproxDecision_sound (r := 5 / 2 * ρ) (by linarith) h
    have heq : 4 * (5 / 2 * ρ) = 2 * 5 * ρ := by ring
    rwa [heq] at hsound
  complete Q hnone := by
    have hle := le_optRadius_of_greedyFourApproxDecision_eq_none (Or.inl hk) hnone
    linarith

/-- Ambient-center `StrictDecisionOracle` with factor `c₀ = 4` (radius `8 * ρ`) in any proper
metric space (in particular, any complete doubling space). -/
noncomputable def ambientFourOracleOfProper {X : Type*} [MetricSpace X] [ProperSpace X]
    (k z : ℕ) (hk : 0 < k) {ρ : ℝ} (hρ : 0 < ρ) : StrictDecisionOracle X k z ρ 4 where
  c₀_ge_one := by norm_num
  decide Q := greedyFourApproxDecision Q (2 * ρ) k z
  sound Q C h := by
    have hsound := greedyFourApproxDecision_sound (r := 2 * ρ) (by linarith) h
    have heq : 4 * (2 * ρ) = 2 * 4 * ρ := by ring
    rwa [heq] at hsound
  complete Q hnone :=
    lt_optRadius_of_greedyFourApproxDecision_eq_none_of_proper hk hnone

/-! ### Explicit `O(|Q|²)` operation-cost bound for greedy disk-covering -/

/-- Exact operation count for one incremental greedy disk-covering call on a point set of size `n`
(building the `n × n` distance/adjacency table, scanning at most `n` candidate centers per active
round, and updating neighbor counts at most once per removed point). -/
@[expose] def greedyDecisionOps (n : ℕ) : ℕ :=
  n * n + n * n + n * n

/-- One greedy decision call uses `≤ 3 * n ^ 2` operations. -/
theorem greedyDecisionOps_le (n : ℕ) : greedyDecisionOps n ≤ 3 * n ^ 2 := by
  simp only [greedyDecisionOps, sq]
  omega

/-- Testing all `n + 1` prefixes `Q_0, ..., Q_n` in `HandleArrival` Step 2 takes at most
`3 * (n + 1) ^ 3` operations. -/
theorem prefixSearchOps_le (n : ℕ) :
    (Finset.range (n + 1)).sum greedyDecisionOps ≤ 3 * (n + 1) ^ 3 := by
  have hle : ∀ i ∈ Finset.range (n + 1), greedyDecisionOps i ≤ 3 * (n + 1) ^ 2 := by
    intro i hi
    have hi_le : i ≤ n + 1 := Nat.le_of_lt (Finset.mem_range.1 hi)
    exact (greedyDecisionOps_le i).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hi_le 2))
  calc (Finset.range (n + 1)).sum greedyDecisionOps
      ≤ (Finset.range (n + 1)).sum (fun _ ↦ 3 * (n + 1) ^ 2) := Finset.sum_le_sum hle
    _ = (n + 1) * (3 * (n + 1) ^ 2) := by simp
    _ = 3 * (n + 1) ^ 3 := by ring

/-! ### Discrepancy witness: discrete `r`/`3r` greedy vs. ambient-center optimum -/

/-- Concrete 7-point counterexample in `ℝ` (`k = 1`, `z = 3`, `r = 1`) showing that
`charikarThreeApproxDecision` (using heavy-ball radius `r` around points in `Q`) returns `none`
even though the ambient-space optimum satisfies `optRadius 1 3 Q ≤ 1` (achieved by `closedBall 1 1`
covering `{0, 0, 2, 2}` with 3 outliers `{100, 100.1, 100.2}`). -/
theorem counterexample_charikar_discrete_vs_ambient :
    ∃ Q : Finset (TimedPoint ℝ),
      optRadius 1 3 Q ≤ 1 ∧ charikarThreeApproxDecision Q 1 1 3 = none := by
  classical
  let p₁ : TimedPoint ℝ := ⟨0, 1⟩
  let p₂ : TimedPoint ℝ := ⟨0, 2⟩
  let p₃ : TimedPoint ℝ := ⟨2, 3⟩
  let p₄ : TimedPoint ℝ := ⟨2, 4⟩
  let p₅ : TimedPoint ℝ := ⟨100, 5⟩
  let p₆ : TimedPoint ℝ := ⟨100.1, 6⟩
  let p₇ : TimedPoint ℝ := ⟨100.2, 7⟩
  let Q : Finset (TimedPoint ℝ) := {p₁, p₂, p₃, p₄, p₅, p₆, p₇}
  refine ⟨Q, ?_, ?_⟩
  · -- Ambient ball `closedBall 1 1` covers `{p₁, p₂, p₃, p₄}` leaving 3 outliers `{p₅, p₆, p₇}`.
    refine optRadius_le (C := {(1 : ℝ)})
      ⟨by norm_num, by simp, coversWithOutliers_iff.2 ⟨{p₅, p₆, p₇}, ?_, ?_, ?_⟩⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> simp [Q]
    · exact Finset.card_le_three
    · intro p hp hpO
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpO
      refine ⟨1, Finset.mem_singleton_self 1, ?_⟩
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num [p₁, Real.dist_eq]
      · norm_num [p₂, Real.dist_eq]
      · norm_num [p₃, Real.dist_eq]
      · norm_num [p₄, Real.dist_eq]
      · exact absurd rfl hpO.1
      · exact absurd rfl hpO.2.1
      · exact absurd rfl hpO.2.2
  · -- In round 1, `|uncoveredBall Q 100 1| = 3`, while `|uncoveredBall Q 0 1| = 2` and
    -- `|uncoveredBall Q 2 1| = 2`, so the greedy maximizer `x` must be in `{p₅, p₆, p₇}`.
    have hQne : Q.Nonempty := ⟨p₁, by simp [Q]⟩
    -- Prove every point in `{p₁, p₂, p₃, p₄}` has heavy-ball card ≤ 2, while `p₅` has card ≥ 3.
    have hcard_p5 : 3 ≤ (uncoveredBall Q p₅.point 1).card := by
      have hsub : ({p₅, p₆, p₇} : Finset (TimedPoint ℝ)) ⊆ uncoveredBall Q p₅.point 1 := by
        intro q hq
        rw [mem_uncoveredBall]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨by simp [Q], by simp [p₅]⟩
        · refine ⟨by simp [Q], ?_⟩
          norm_num [p₅, p₆, Real.dist_eq]
        · refine ⟨by simp [Q], ?_⟩
          norm_num [p₅, p₇, Real.dist_eq]
      have h3 : ({p₅, p₆, p₇} : Finset (TimedPoint ℝ)).card = 3 := by
        have h56 : p₅ ≠ p₆ := fun h ↦ by
          have := congrArg TimedPoint.arrTime h; norm_num [p₅, p₆] at this
        have h57 : p₅ ≠ p₇ := fun h ↦ by
          have := congrArg TimedPoint.arrTime h; norm_num [p₅, p₇] at this
        have h67 : p₆ ≠ p₇ := fun h ↦ by
          have := congrArg TimedPoint.arrTime h; norm_num [p₆, p₇] at this
        rw [Finset.card_insert_of_notMem (by simp [h56, h57]),
          Finset.card_insert_of_notMem (by simp [h67]), Finset.card_singleton]
      exact h3 ▸ Finset.card_le_card hsub
    have hcard_small : ∀ q ∈ ({p₁, p₂, p₃, p₄} : Finset (TimedPoint ℝ)),
        (uncoveredBall Q q.point 1).card ≤ 2 := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · have hsub : uncoveredBall Q p₁.point 1 ⊆ {p₁, p₂} := by
          intro y hy
          rw [mem_uncoveredBall] at hy
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · norm_num [p₁, p₃, Real.dist_eq] at hy
          · norm_num [p₁, p₄, Real.dist_eq] at hy
          · norm_num [p₁, p₅, Real.dist_eq] at hy
          · norm_num [p₁, p₆, Real.dist_eq] at hy
          · norm_num [p₁, p₇, Real.dist_eq] at hy
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · have hsub : uncoveredBall Q p₂.point 1 ⊆ {p₁, p₂} := by
          intro y hy
          rw [mem_uncoveredBall] at hy
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · norm_num [p₂, p₃, Real.dist_eq] at hy
          · norm_num [p₂, p₄, Real.dist_eq] at hy
          · norm_num [p₂, p₅, Real.dist_eq] at hy
          · norm_num [p₂, p₆, Real.dist_eq] at hy
          · norm_num [p₂, p₇, Real.dist_eq] at hy
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · have hsub : uncoveredBall Q p₃.point 1 ⊆ {p₃, p₄} := by
          intro y hy
          rw [mem_uncoveredBall] at hy
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num [p₃, p₁, Real.dist_eq] at hy
          · norm_num [p₃, p₂, Real.dist_eq] at hy
          · exact Or.inl rfl
          · exact Or.inr rfl
          · norm_num [p₃, p₅, Real.dist_eq] at hy
          · norm_num [p₃, p₆, Real.dist_eq] at hy
          · norm_num [p₃, p₇, Real.dist_eq] at hy
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · have hsub : uncoveredBall Q p₄.point 1 ⊆ {p₃, p₄} := by
          intro y hy
          rw [mem_uncoveredBall] at hy
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num [p₄, p₁, Real.dist_eq] at hy
          · norm_num [p₄, p₂, Real.dist_eq] at hy
          · exact Or.inl rfl
          · exact Or.inr rfl
          · norm_num [p₄, p₅, Real.dist_eq] at hy
          · norm_num [p₄, p₆, Real.dist_eq] at hy
          · norm_num [p₄, p₇, Real.dist_eq] at hy
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    -- Show that after 1 step, `{p₁, p₂, p₃, p₄}` all remain uncovered, so `card ≥ 4 > 3`.
    simp only [charikarThreeApproxDecision, greedyCoverDecision, greedyCoverLoop, greedyCoverStep,
      hQne, and_self, ↓reduceDIte]
    set hex := Finset.exists_max_image Q (fun x ↦ (uncoveredBall Q x.point 1).card) hQne
    set x := hex.choose
    have hxQ : x ∈ Q := hex.choose_spec.1
    have hx_ge3 : 3 ≤ (uncoveredBall Q x.point 1).card :=
      hcard_p5.trans (hex.choose_spec.2 p₅ (by simp [Q]))
    have hx_big : x = p₅ ∨ x = p₆ ∨ x = p₇ := by
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hxQ
      rcases hxQ with hx | hx | hx | hx | hx | hx | hx
      · rw [hx] at hx_ge3; exact absurd (hx_ge3.trans (hcard_small p₁ (by simp))) (by norm_num)
      · rw [hx] at hx_ge3; exact absurd (hx_ge3.trans (hcard_small p₂ (by simp))) (by norm_num)
      · rw [hx] at hx_ge3; exact absurd (hx_ge3.trans (hcard_small p₃ (by simp))) (by norm_num)
      · rw [hx] at hx_ge3; exact absurd (hx_ge3.trans (hcard_small p₄ (by simp))) (by norm_num)
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
    have h4_sub : ({p₁, p₂, p₃, p₄} : Finset (TimedPoint ℝ)) ⊆
        Q.filter (fun y ↦ 3 < dist x.point y.point) := by
      intro y hy
      rw [Finset.mem_filter]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hx_big with hx | hx | hx <;>
        rcases hy with rfl | rfl | rfl | rfl <;>
        refine ⟨by simp [Q], ?_⟩ <;>
        rw [hx] <;>
        norm_num [p₁, p₂, p₃, p₄, p₅, p₆, p₇, Real.dist_eq]
    have h4_card : ({p₁, p₂, p₃, p₄} : Finset (TimedPoint ℝ)).card = 4 := by
      have hne : ∀ a b : TimedPoint ℝ, a.arrTime ≠ b.arrTime → a ≠ b :=
        fun a b h heq ↦ h (congrArg TimedPoint.arrTime heq)
      have h12 : p₁ ≠ p₂ := hne _ _ (by norm_num [p₁, p₂])
      have h13 : p₁ ≠ p₃ := hne _ _ (by norm_num [p₁, p₃])
      have h14 : p₁ ≠ p₄ := hne _ _ (by norm_num [p₁, p₄])
      have h23 : p₂ ≠ p₃ := hne _ _ (by norm_num [p₂, p₃])
      have h24 : p₂ ≠ p₄ := hne _ _ (by norm_num [p₂, p₄])
      have h34 : p₃ ≠ p₄ := hne _ _ (by norm_num [p₃, p₄])
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
    have hgt3 : 3 < (Q.filter fun y ↦ 3 < dist x.point y.point).card := by
      have := h4_card ▸ Finset.card_le_card h4_sub
      omega
    simp only [mul_one, ite_eq_right_iff, reduceCtorEq, imp_false, not_le]
    exact hgt3

end Papers.arxiv_2109_11853
