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

public import Papers.arxiv_2108_04112.LocalExploration

/-!
# Repeated Local Exploration Machine and Zero-Queue Step Bound

This module provides the multi-attempt stub-queue exploration machinery supporting repaired
Proposition 4.4 (``, L948–981) of Section 4.1 of Ivan
Kryven and Rik Versendaal, *Giant component in the configuration model under geometric constraints*
(`arXiv:2108.04112`), under standard Lean axioms:

1. **Multi-attempt state helpers & computable selector**: `emptyStubState`, `pauseStubState`,
   `stubCompInv_nextAttempt`, and `nextUnseenPosDeg` (selecting unseen vertices of degree `≥ 1`
   in compartment `i`).
2. **Repeated exploration & fiber determinism**: `repeatExplore`, its monotonicity/step/distance
   bounds, `StubInv` and `StubCompInv` preservation, and balanced-fiber determinism.
3. **Single-attempt zero-queue bound**: `balSet_runSteps_totalQueue_zero_le`, bounding the balanced
   fiber probability that one `T₁`-step attempt initiated with positive `totalQueue` hits
   `totalQueue = 0` by `q_root * μ.real E`.

## Main declarations

- `Papers.arxiv_2108_04112.emptyStubState`, `Papers.arxiv_2108_04112.pauseStubState`,
  `Papers.arxiv_2108_04112.nextUnseenPosDeg`, `Papers.arxiv_2108_04112.repeatExplore`
- `Papers.arxiv_2108_04112.repeatExplore_spec`
- `Papers.arxiv_2108_04112.repeatExplore_congr_of_agreesOn`
- `Papers.arxiv_2108_04112.balSet_runSteps_totalQueue_zero_le`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4.1 ``, L948–981):
- Repeated attempt loop & degree-`≥ 1` selector supporting Proposition 4.4.

## Formalization Notes

- Selecting a vertex of degree `0` deterministically halts in `1` step (Erratum #3); our
  computable selector `nextUnseenPosDeg` filters for `1 ≤ deg v`, guaranteed nonempty under
  `0 < μ_D` and `ConvergentDegreeSeq`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

/-! ### 1. Empty / Paused Explorer States and Degree-≥1 Selector -/

section RepeatedHelpers

/-- Empty initial `StubState` with no exposed stubs or vertices and `totalQueue = 0`. -/
def emptyStubState {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) : StubState deg where
  A := ∅
  f := id
  V_seen := ∅
  V_cur := ∅
  Q_cur := []
  Q_next := []
  Q_abandoned := []
  gen := 0

theorem emptyStubState_def {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) :
    emptyStubState deg = ⟨∅, id, ∅, ∅, [], [], [], 0⟩ := by rfl

@[simp]
theorem emptyStubState_totalQueue {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) :
    (emptyStubState deg).totalQueue = 0 := by
  simp [StubState.totalQueue_def, emptyStubState_def]

@[simp]
theorem emptyStubState_A {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) :
    (emptyStubState deg).A = ∅ := by rfl

@[simp]
theorem emptyStubState_f {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) :
    (emptyStubState deg).f = id := by rfl

@[simp]
theorem emptyStubState_V_seen {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) :
    (emptyStubState deg).V_seen = ∅ := by rfl

theorem stubInv_emptyStubState {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) :
    StubInv (emptyStubState deg) where
  f_closed _ h := absurd h (Finset.notMem_empty _)
  V_cur_sub := Finset.Subset.rfl
  Q_cur_nodup := List.nodup_nil
  Q_next_nodup := List.nodup_nil
  Q_ab_nodup := List.nodup_nil
  A_disj_Q_cur _ h := by simp [emptyStubState_def] at h
  A_disj_Q_next _ h := by simp [emptyStubState_def] at h
  A_disj_Q_ab _ h := by simp [emptyStubState_def] at h
  Q_cur_disj_next _ h := by simp [emptyStubState_def] at h
  Q_cur_disj_ab _ h := by simp [emptyStubState_def] at h
  Q_next_disj_ab _ h := by simp [emptyStubState_def] at h
  halfEdges_eq h := by simp [emptyStubState_def]
  Q_cur_in_V_cur _ h := by simp [emptyStubState_def] at h
  Q_next_in_V_cur _ h := by simp [emptyStubState_def] at h

theorem agreesOn_emptyStubState {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    AgreesOn (emptyStubState deg).A (emptyStubState deg).f σ :=
  agreesOn_iff.mpr fun _ h ↦ absurd h (Finset.notMem_empty _)

/-- Pause an ongoing `StubState` by moving all remaining `Q_cur`/`Q_next` stubs to `Q_abandoned`
and clearing `V_cur`, keeping `(A, f, V_seen)` intact for subsequent fresh explorations. -/
def pauseStubState {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) : StubState deg where
  A := st.A
  f := st.f
  V_seen := st.V_seen
  V_cur := ∅
  Q_cur := []
  Q_next := []
  Q_abandoned := st.Q_abandoned ++ st.Q_cur ++ st.Q_next
  gen := 0

theorem pauseStubState_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (st : StubState deg) :
    pauseStubState st = ⟨st.A, st.f, st.V_seen, ∅, [], [],
      st.Q_abandoned ++ st.Q_cur ++ st.Q_next, 0⟩ := by rfl

@[simp]
theorem pauseStubState_totalQueue {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) : (pauseStubState st).totalQueue = 0 := by
  simp [StubState.totalQueue_def, pauseStubState_def]

@[simp]
theorem pauseStubState_A {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) : (pauseStubState st).A = st.A := by rfl

@[simp]
theorem pauseStubState_f {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) : (pauseStubState st).f = st.f := by rfl

@[simp]
theorem pauseStubState_V_seen {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) : (pauseStubState st).V_seen = st.V_seen := by rfl

theorem stubInv_pauseStubState {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {st : StubState deg} (hinv : StubInv st) : StubInv (pauseStubState st) := by
  rw [pauseStubState_def]
  refine
    { f_closed := hinv.f_closed
      V_cur_sub := Finset.empty_subset _
      Q_cur_nodup := List.nodup_nil
      Q_next_nodup := List.nodup_nil
      Q_ab_nodup := ?_
      A_disj_Q_cur := fun _ h ↦ by simp at h
      A_disj_Q_next := fun _ h ↦ by simp at h
      A_disj_Q_ab := fun h hh ↦ ?_
      Q_cur_disj_next := fun _ h ↦ by simp at h
      Q_cur_disj_ab := fun _ h ↦ by simp at h
      Q_next_disj_ab := fun _ h ↦ by simp at h
      halfEdges_eq := fun h ↦ ?_
      Q_cur_in_V_cur := fun _ h ↦ by simp at h
      Q_next_in_V_cur := fun _ h ↦ by simp at h }
  · refine (hinv.Q_ab_nodup.append hinv.Q_cur_nodup fun x hx1 hx2 ↦
      hinv.Q_cur_disj_ab x hx2 hx1).append hinv.Q_next_nodup fun x hx h3 ↦ ?_
    rcases List.mem_append.mp hx with h1 | h2
    · exact hinv.Q_next_disj_ab x h3 h1
    · exact hinv.Q_cur_disj_next x h2 h3
  · simp only [List.mem_append] at hh
    rcases hh with (h1 | h2) | h3
    · exact hinv.A_disj_Q_ab h h1
    · exact hinv.A_disj_Q_cur h h2
    · exact hinv.A_disj_Q_next h h3
  · simp only [List.mem_append, List.not_mem_nil, false_or]
    rw [hinv.halfEdges_eq h]; tauto

theorem stubCompInv_nextAttempt {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {st : StubState deg} (hagr : AgreesOn st.A st.f σ) (v : CompartmentVertex d k m) :
    StubCompInv σ v (st.nextAttempt v) := by
  rw [StubState.nextAttempt_def]
  exact
    { agrees := hagr
      v₀_mem := Finset.mem_singleton_self v
      V_cur_sub_comp := fun _ h ↦ (Finset.mem_singleton.mp h) ▸ self_mem_componentFinset σ v
      torusDist_cur := fun h hh ↦ by
        rw [mem_vertexHalfEdges.mp hh, ProbabilityTheory.torusDist_self]
      torusDist_next := fun _ h ↦ by simp at h }

/-- Computable selector picking the smallest-index unseen vertex of degree `≥ 1` in compartment
`i`, returning `none` if no such vertex exists. -/
def nextUnseenPosDeg {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (i : CompartmentIdx d k) (V_seen : Finset (CompartmentVertex d k m)) :
    Option (CompartmentVertex d k m) :=
  let S := (Finset.univ : Finset (Fin m)).filter fun s ↦ (i, s) ∉ V_seen ∧ 1 ≤ deg (i, s)
  if h : S.Nonempty then some (i, S.min' h) else none

theorem nextUnseenPosDeg_def {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (i : CompartmentIdx d k) (V_seen : Finset (CompartmentVertex d k m)) :
    nextUnseenPosDeg deg i V_seen =
      let S := (Finset.univ : Finset (Fin m)).filter fun s ↦ (i, s) ∉ V_seen ∧ 1 ≤ deg (i, s)
      if h : S.Nonempty then some (i, S.min' h) else none := by rfl

theorem nextUnseenPosDeg_spec {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {i : CompartmentIdx d k} {V_seen : Finset (CompartmentVertex d k m)}
    {v : CompartmentVertex d k m} (hv : nextUnseenPosDeg deg i V_seen = some v) :
    v ∈ compartmentFinset d k m i ∧ v ∉ V_seen ∧ 1 ≤ deg v := by
  rw [nextUnseenPosDeg_def] at hv
  dsimp only at hv
  split_ifs at hv with hne
  have hm := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  cases hv
  exact ⟨mem_compartmentFinset.mpr rfl, hm.2.1, hm.2.2⟩

theorem nextUnseenPosDeg_isSome_of_lt {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (i : CompartmentIdx d k) (V_seen : Finset (CompartmentVertex d k m))
    (hlt : #(V_seen.filter (·.1 = i)) < #((compartmentFinset d k m i).filter (fun x ↦ 1 ≤ deg x))) :
    ∃ v, nextUnseenPosDeg deg i V_seen = some v := by
  let S := (Finset.univ : Finset (Fin m)).filter fun s ↦ (i, s) ∉ V_seen ∧ 1 ≤ deg (i, s)
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have hsub : (compartmentFinset d k m i).filter (fun x ↦ 1 ≤ deg x) ⊆
        V_seen.filter (·.1 = i) := fun x hx ↦ by
      obtain ⟨hxi, hdeg⟩ := Finset.mem_filter.mp hx
      have h1 : x.1 = i := mem_compartmentFinset.mp hxi
      have hn := hemp (Finset.mem_univ x.2)
      simp only [not_and] at hn
      have hV : x ∈ V_seen := by
        by_contra hnv
        have heq : (i, x.2) = x := Prod.ext h1.symm rfl
        exact (hn (by rwa [heq]) (by rwa [heq])).elim
      exact Finset.mem_filter.mpr ⟨hV, h1⟩
    exact not_le_of_gt hlt (Finset.card_le_card hsub)
  rw [nextUnseenPosDeg_def]
  refine ⟨(i, S.min' hne), ?_⟩
  dsimp only
  split_ifs with h1
  · rfl
  · exact absurd hne h1

end RepeatedHelpers

/-! ### 2. Repeated Exploration State Machine and Determinism -/

section RepeatExplore

/-- Repeatedly run up to `r` Phase-1 BFS attempts of `T₁` steps from unseen degree-`≥ 1` vertices
in compartment `i`, stopping at the first attempt whose `totalQueue` remains positive after `T₁`
steps. -/
def repeatExplore {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T₁ : ℕ) (i : CompartmentIdx d k) :
    ℕ → Equiv.Perm (SimpleGraph.HalfEdge deg) → StubState deg →
      StubState deg × Option (CompartmentVertex d k m)
  | 0, _, st => (st, none)
  | r + 1, σ, st =>
    match nextUnseenPosDeg deg i st.V_seen with
    | none => (st, none)
    | some v =>
      let stop0 := fun s : StubState deg ↦ decide (s.totalQueue = 0)
      let st₁ := runSteps T₁ stop0 σ (st.nextAttempt v)
      if st₁.totalQueue = 0 then repeatExplore T₁ i r σ st₁ else (st₁, some v)

theorem repeatExplore_zero {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T₁ : ℕ) (i : CompartmentIdx d k) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) : repeatExplore T₁ i 0 σ st = (st, none) := by rfl

theorem repeatExplore_succ {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T₁ : ℕ) (i : CompartmentIdx d k) (r : ℕ) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) :
    repeatExplore T₁ i (r + 1) σ st =
      match nextUnseenPosDeg deg i st.V_seen with
      | none => (st, none)
      | some v =>
        let stop0 := fun s : StubState deg ↦ decide (s.totalQueue = 0)
        let st₁ := runSteps T₁ stop0 σ (st.nextAttempt v)
        if st₁.totalQueue = 0 then repeatExplore T₁ i r σ st₁ else (st₁, some v) := by rfl

theorem repeatExplore_spec {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (T₁ : ℕ) (i : CompartmentIdx d k) (r : ℕ)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {st : StubState deg} (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) :
    let res := repeatExplore T₁ i r σ st
    st.A ⊆ res.1.A ∧ st.V_seen ⊆ res.1.V_seen ∧
      #(res.1.A \ st.A) ≤ 2 * r * T₁ ∧
      #(res.1.V_seen \ st.V_seen) ≤ r * (T₁ + 1) ∧
      StubInv res.1 ∧ AgreesOn st.A st.f res.1.f ∧ AgreesOn res.1.A res.1.f σ ∧
      (∀ v, res.2 = some v →
        v ∈ compartmentFinset d k m i ∧ 0 < res.1.totalQueue ∧ res.1.gen ≤ T₁ ∧
          StubCompInv σ v res.1) := by
  have hσ : Function.Involutive σ := (isAllowedPartialMatching_iff.mp hallow).1
  induction r generalizing st with
  | zero =>
    rw [repeatExplore_zero]
    exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, by simp, by simp, hinv,
      agreesOn_iff.mpr (fun _ _ ↦ rfl), hagr, fun _ h ↦ by simp at h⟩
  | succ r ih =>
    rw [repeatExplore_succ]
    cases hsel : nextUnseenPosDeg deg i st.V_seen with
    | none =>
      exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, by simp, by simp, hinv,
        agreesOn_iff.mpr (fun _ _ ↦ rfl), hagr, fun _ h ↦ by simp at h⟩
    | some v =>
      dsimp only
      obtain ⟨hvi, hv_not_seen, _⟩ := nextUnseenPosDeg_spec hsel
      let stop0 := fun s : StubState deg ↦ decide (s.totalQueue = 0)
      let st_a := st.nextAttempt v
      let st₁ := runSteps T₁ stop0 σ st_a
      have hst_a_A : st_a.A = st.A := by simp [st_a, StubState.nextAttempt_def]
      have hst_a_f : st_a.f = st.f := by simp [st_a, StubState.nextAttempt_def]
      have hst_a_V : st_a.V_seen = insert v st.V_seen := by simp [st_a, StubState.nextAttempt_def]
      have hst_a_gen : st_a.gen = 0 := by simp [st_a, StubState.nextAttempt_def]
      have hinv_a : StubInv st_a := hinv.nextAttempt hv_not_seen
      have hagr_a : AgreesOn st_a.A st_a.f σ := by rwa [hst_a_A, hst_a_f]
      obtain ⟨hinv₁, hagr₁⟩ := StubInv.runSteps hσ T₁ stop0 hinv_a hagr_a
      have hcinv₁ : StubCompInv σ v st₁ :=
        (stubCompInv_nextAttempt hagr v).runSteps hallow T₁ stop0 hinv_a
      have hb₁ := runSteps_bounds T₁ stop0 σ st_a
      have hA_sub₁ : st.A ⊆ st₁.A := by simpa [hst_a_A] using hb₁.1
      have hV_sub₁ : st.V_seen ⊆ st₁.V_seen :=
        (Finset.subset_insert v st.V_seen).trans (by simpa [hst_a_V] using hb₁.2.1)
      have hA_card₁ : #(st₁.A \ st.A) ≤ 2 * T₁ := by simpa [hst_a_A] using hb₁.2.2.2.1
      have hV_card₁ : #(st₁.V_seen \ st.V_seen) ≤ T₁ + 1 := by
        have hsub : st₁.V_seen \ st.V_seen ⊆ insert v (st₁.V_seen \ st_a.V_seen) := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
          by_cases hxv : x = v
          · exact .inl hxv
          · exact .inr ⟨hx.1, fun hxa ↦ hx.2 (by simpa [hst_a_V, hxv] using hxa)⟩
        have hbV : #(st₁.V_seen \ st_a.V_seen) ≤ T₁ := hb₁.2.2.2.2.1
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
      have hagr_old₁ : AgreesOn st.A st.f st₁.f := by
        simpa [hst_a_A, hst_a_f] using agreesOn_runSteps_of_agreesOn hσ T₁ stop0 hinv_a hagr_a
      split_ifs with hq0
      · obtain ⟨hA₂, hV₂, hAc₂, hVc₂, hinv₂, hagr_old₂, hagr₂, hsome₂⟩ := ih hinv₁ hagr₁
        have hAt : #((repeatExplore T₁ i r σ st₁).1.A \ st.A) ≤ 2 * (r + 1) * T₁ := by
          have hsub : (repeatExplore T₁ i r σ st₁).1.A \ st.A ⊆
              ((repeatExplore T₁ i r σ st₁).1.A \ st₁.A) ∪ (st₁.A \ st.A) := fun x hx ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
            by_cases hx1 : x ∈ st₁.A <;> [exact .inr ⟨hx1, hx.2⟩; exact .inl ⟨hx.1, hx1⟩]
          have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          nlinarith [hle, hAc₂, hA_card₁]
        have hVt : #((repeatExplore T₁ i r σ st₁).1.V_seen \ st.V_seen) ≤ (r + 1) * (T₁ + 1) := by
          have hsub : (repeatExplore T₁ i r σ st₁).1.V_seen \ st.V_seen ⊆
              ((repeatExplore T₁ i r σ st₁).1.V_seen \ st₁.V_seen) ∪ (st₁.V_seen \ st.V_seen) :=
            fun x hx ↦ by
              simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
              by_cases hx1 : x ∈ st₁.V_seen <;> [exact .inr ⟨hx1, hx.2⟩; exact .inl ⟨hx.1, hx1⟩]
          have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          nlinarith [hle, hVc₂, hV_card₁]
        refine ⟨hA_sub₁.trans hA₂, hV_sub₁.trans hV₂, hAt, hVt, hinv₂, agreesOn_iff.mpr fun x hx ↦
          (agreesOn_iff.mp hagr_old₂ x (hA_sub₁ hx)).trans (agreesOn_iff.mp hagr_old₁ x hx), hagr₂,
          hsome₂⟩
      · refine ⟨hA_sub₁, hV_sub₁, hA_card₁.trans (by nlinarith),
          hV_card₁.trans (by nlinarith), hinv₁, hagr_old₁, hagr₁, fun w hw ↦ ?_⟩
        cases hw
        refine ⟨hvi, Nat.pos_of_ne_zero hq0, ?_, hcinv₁⟩
        have hg := hb₁.2.2.2.2.2.2
        rwa [hst_a_gen, zero_add] at hg

theorem repeatExplore_congr_of_agreesOn {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (T₁ : ℕ) (i : CompartmentIdx d k) (r : ℕ)
    {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {st : StubState deg} (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ)
    (hagr' : AgreesOn (repeatExplore T₁ i r σ st).1.A (repeatExplore T₁ i r σ st).1.f σ') :
    repeatExplore T₁ i r σ' st = repeatExplore T₁ i r σ st := by
  have hσ : Function.Involutive σ := (isAllowedPartialMatching_iff.mp hallow).1
  induction r generalizing st with
  | zero => rw [repeatExplore_zero, repeatExplore_zero]
  | succ r ih =>
    rw [repeatExplore_succ, repeatExplore_succ]
    cases hsel : nextUnseenPosDeg deg i st.V_seen with
    | none => rfl
    | some v =>
      dsimp only
      obtain ⟨-, hv_not_seen, _⟩ := nextUnseenPosDeg_spec hsel
      let stop0 := fun s : StubState deg ↦ decide (s.totalQueue = 0)
      let st_a := st.nextAttempt v
      let st₁ := runSteps T₁ stop0 σ st_a
      have hst_a_A : st_a.A = st.A := by simp [st_a, StubState.nextAttempt_def]
      have hst_a_f : st_a.f = st.f := by simp [st_a, StubState.nextAttempt_def]
      have hinv_a : StubInv st_a := hinv.nextAttempt hv_not_seen
      have hagr_a : AgreesOn st_a.A st_a.f σ := by rwa [hst_a_A, hst_a_f]
      obtain ⟨hinv₁, hagr₁⟩ := StubInv.runSteps hσ T₁ stop0 hinv_a hagr_a
      have hres_eq : (if st₁.totalQueue = 0 then repeatExplore T₁ i r σ st₁ else (st₁, some v)) =
          repeatExplore T₁ i (r + 1) σ st := by
        rw [repeatExplore_succ, hsel]
      rw [← hres_eq] at hagr'
      split_ifs at hagr' with hq0
      · have hsp_r := repeatExplore_spec T₁ i r hallow hinv₁ hagr₁
        have hagr₁' : AgreesOn st₁.A st₁.f σ' := agreesOn_iff.mpr fun x hx ↦
          (agreesOn_iff.mp hagr' x (hsp_r.1 hx)).trans
            (agreesOn_iff.mp hsp_r.2.2.2.2.2.1 x hx)
        have hst₁_eq : runSteps T₁ stop0 σ' st_a = st₁ :=
          runSteps_congr_of_agreesOn T₁ stop0 hagr₁ hagr₁'
        rw [hst₁_eq]; split_ifs
        exact ih hinv₁ hagr₁ hagr'
      · have hst₁_eq : runSteps T₁ stop0 σ' st_a = st₁ :=
          runSteps_congr_of_agreesOn T₁ stop0 hagr₁ hagr'
        rw [hst₁_eq]; split_ifs; rfl

end RepeatExplore

/-! ### 3. Single-Attempt Zero-Queue Probability Bound -/

section ZeroQueueBound

/-- Starting from any `st_init` satisfying `StubInv st_init` with `1 ≤ st_init.totalQueue` and
compartment `V_seen` headroom `T₁`, the balanced fiber probability that `runSteps T₁ stop0 σ`
reaches `totalQueue = 0` is at most `q_root * μ.real E`. -/
theorem balSet_runSteps_totalQueue_zero_le {d k m B_max : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {θ δ_exp ε_A ε_coll q_root s_step ρ_step : ℝ}
    (hq : q_root ∈ Set.Ioo (0 : ℝ) 1) (hs : s_step ∈ Set.Ioo q_root 1)
    (hεc : ε_coll ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hdeg_sub : ∀ c S, S ⊆ compartmentFinset d k m c → (#S : ℝ) ≤ δ_exp * (m : ℝ) →
      ∑ x ∈ S, (deg x : ℝ) ≤ ε_A * (m : ℝ))
    (hloc : ∀ (i : CompartmentIdx d k) (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      h' ∈ unexposedComp A i →
      (compartmentModelMeasure deg).real
          ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩
            {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
        ε_coll * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∧
      ∀ t_base ∈ ({q_root, s_step} : Set ℝ),
        ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ},
          t_base ^ stepDelta deg σ A V_seen B_max h' ∂(compartmentModelMeasure deg) ≤
          (if t_base = q_root then 1 else ρ_step) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (T₁ : ℕ) {st_init : StubState deg} (hinv : StubInv st_init) (hq_pos : 1 ≤ st_init.totalQueue)
    (hV_cap : ∀ c, (#(st_init.V_seen.filter (·.1 = c)) : ℝ) + (T₁ : ℝ) ≤ δ_exp * (m : ℝ)) :
    let stop0 := fun s : StubState deg ↦ decide (s.totalQueue = 0)
    let μ := compartmentModelMeasure deg
    let E := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st_init.A st_init.f σ}
    μ.real (E ∩ {σ | (runSteps T₁ stop0 σ st_init).totalQueue = 0}) ≤ q_root * μ.real E := by
  intro stop0 μ E
  let step := fun σ s ↦ if stop0 s then s else stubStep σ s
  let W_q := fun s : StubState deg ↦ q_root ^ (s.totalQueue : ℤ)
  let P_inv (j : ℕ) (st : StubState deg) : Prop :=
    StubInv st ∧ st_init.V_seen ⊆ st.V_seen ∧ #(st.V_seen \ st_init.V_seen) ≤ j
  have hP_step : ∀ j < T₁, ∀ σ st, P_inv j st → IsMacroBalancedMatching deg θ σ →
      AgreesOn st.A st.f σ → P_inv (j + 1) (step σ st) := fun j _ σ st ⟨hi, hs, hc⟩ hb ha ↦ by
    have hσ_inv := (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
      (isMacroBalancedMatching_iff.mp hb).1).1).1
    dsimp only [step]; split_ifs
    · exact ⟨hi, hs, hc.trans (Nat.le_succ _)⟩
    · have hsr : st.V_seen ⊆ (stubStep σ st).V_seen := by
        rw [stubStep_def]
        simpa [show st.rolloverGen.V_seen = st.V_seen by
          rw [StubState.rolloverGen_def]; split_ifs <;> rfl] using
          V_seen_subset_popQCurStep σ st.rolloverGen
      have hcr : #((stubStep σ st).V_seen \ st.V_seen) ≤ 1 := by
        rw [stubStep_def]
        simpa [show st.rolloverGen.V_seen = st.V_seen by
          rw [StubState.rolloverGen_def]; split_ifs <;> rfl] using
          card_V_seen_sdiff_popQCurStep_le σ st.rolloverGen
      have htri : #((stubStep σ st).V_seen \ st_init.V_seen) ≤
          #((stubStep σ st).V_seen \ st.V_seen) + #(st.V_seen \ st_init.V_seen) :=
        (Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          by_cases hxm : x ∈ st.V_seen
          · exact .inr ⟨hxm, hx.2⟩
          · exact .inl ⟨hx.1, hxm⟩).trans (Finset.card_union_le _ _)
      exact ⟨hi.stubStep hσ_inv ha, hs.trans hsr, by omega⟩
  have hA_step : ∀ j < T₁, ∀ σ st, P_inv j st → IsMacroBalancedMatching deg θ σ →
      AgreesOn st.A st.f σ → st.A ⊆ (step σ st).A ∧ AgreesOn st.A st.f (step σ st).f ∧
      AgreesOn (step σ st).A (step σ st).f σ ∧
      (∀ σ', IsMacroBalancedMatching deg θ σ' →
        AgreesOn (step σ st).A (step σ st).f σ' → step σ' st = step σ st) :=
    fun _ _ σ st ⟨hi, _, _⟩ hb ha ↦ stubStep_agrees_bundle stop0
      ((isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
        (isMacroBalancedMatching_iff.mp hb).1).1).1) hi ha
  have hV_cap_j : ∀ j < T₁, ∀ st, P_inv j st →
      ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ) :=
    fun j hj st ⟨_, _, hc⟩ c ↦ by
    have hsub : st.V_seen.filter (·.1 = c) ⊆
        st_init.V_seen.filter (·.1 = c) ∪ (st.V_seen \ st_init.V_seen) := fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have hle_nat : #(st.V_seen.filter (·.1 = c)) ≤ #(st_init.V_seen.filter (·.1 = c)) + T₁ :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    exact ((Nat.cast_le (α := ℝ)).mpr hle_nat).trans (by push_cast; exact hV_cap c)
  have hint : ∫ σ in E, W_q (runSteps T₁ stop0 σ st_init) ∂μ ≤ W_q st_init * μ.real E := by
    dsimp only [E, μ, step]
    simpa [runSteps_def, one_pow, one_mul] using balSet_supermartingale_steps zero_le_one T₁ step
      (fun _ s ↦ W_q s) P_inv hP_step hA_step (fun j hj st hP _ ↦
        (phase_step_integrals hq hs hεc hdeg_sub hloc hP.1 (hV_cap_j j hj st hP)).2.1)
      T₁ 0 (zero_add T₁).le st_init ⟨hinv, Finset.Subset.rfl, by simp⟩
  have hmark := integral_balSet_le_of_nonneg_weight (deg := deg) (E := E)
    {σ | (runSteps T₁ stop0 σ st_init).totalQueue = 0} (by norm_num : (0 : ℝ) < 1)
    (W := fun σ ↦ W_q (runSteps T₁ stop0 σ st_init))
    (fun σ _ ↦ zpow_nonneg hq.1.le _)
    (fun σ hσ ↦ by dsimp only [W_q]; rw [Set.mem_ofPred_eq.mp hσ.2]; norm_num)
  rw [div_one] at hmark
  refine hmark.trans (hint.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg))
  dsimp only [W_q]
  rw [zpow_natCast]
  calc q_root ^ st_init.totalQueue ≤ q_root ^ 1 :=
        pow_le_pow_of_le_one hq.1.le hq.2.le hq_pos
    _ = q_root := pow_one q_root

end ZeroQueueBound

end Papers.arxiv_2108_04112
