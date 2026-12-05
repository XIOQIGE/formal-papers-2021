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

public import Papers.arxiv_2108_04112.StubExplorer

/-!
# Stub Explorer Component Invariants and Step-Budget Bounds

This module establishes the component-closure invariants (`StubCompInv`, `StubClosedInv`),
component-equality upon queue exhaustion (`componentFinset_eq_V_cur_of_empty`), and step-wise
monotonicity, cardinality, generation, and per-compartment half-edge budget bounds for
`runSteps` and `runGenSteps`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal

/-! ### 1. Component and Closure Invariants -/

/-- Component and BFS-distance invariants of a `StubState` relative to `σ` and root `v₀`. -/
structure StubCompInv {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (v₀ : CompartmentVertex d k m)
    (st : StubState deg) : Prop where
  agrees : AgreesOn st.A st.f σ
  v₀_mem : v₀ ∈ st.V_cur
  V_cur_sub_comp : st.V_cur ⊆ componentFinset σ v₀
  torusDist_cur : ∀ h ∈ st.Q_cur, ProbabilityTheory.torusLeeDist v₀.1 h.1.1 ≤ st.gen
  torusDist_next : ∀ h ∈ st.Q_next, ProbabilityTheory.torusLeeDist v₀.1 h.1.1 ≤ st.gen + 1

/-- Single-attempt closure invariants ensuring no edge leaves `st.V_cur` outside active queues. -/
structure StubClosedInv {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) : Prop where
  ab_empty : st.Q_abandoned = []
  V_seen_sub_cur : st.V_seen ⊆ st.V_cur
  no_Q_escape : ∀ h : SimpleGraph.HalfEdge deg, h.1 ∈ st.V_cur → σ h ≠ h →
    (σ h).1 ∈ st.V_cur ∨ h ∈ st.Q_cur ∨ h ∈ st.Q_next

theorem StubCompInv.init {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (v₀ : CompartmentVertex d k m) :
    StubCompInv σ v₀ (StubState.init deg v₀) := by
  rw [StubState.init_def]
  exact
    { agrees := agreesOn_iff.mpr fun _ h ↦ absurd h (Finset.notMem_empty _)
      v₀_mem := Finset.mem_singleton_self v₀
      V_cur_sub_comp := fun _ h ↦ (Finset.mem_singleton.mp h) ▸ self_mem_componentFinset σ v₀
      torusDist_cur := fun h hh ↦ by
        rw [mem_vertexHalfEdges.mp hh, ProbabilityTheory.torusDist_self]
      torusDist_next := fun _ h ↦ by simp at h }

theorem StubClosedInv.init {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (v₀ : CompartmentVertex d k m) :
    StubClosedInv σ (StubState.init deg v₀) := by
  rw [StubState.init_def]
  exact
    { ab_empty := rfl
      V_seen_sub_cur := Finset.Subset.rfl
      no_Q_escape := fun h hh _ ↦ .inr (.inl (by simpa using Finset.mem_singleton.mp hh)) }

theorem StubCompInv.nextAttempt {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {v₀ : CompartmentVertex d k m}
    {st : StubState deg} (hcinv : StubCompInv σ v₀ st) (v : CompartmentVertex d k m) :
    StubCompInv σ v (st.nextAttempt v) := by
  rw [StubState.nextAttempt_def]
  exact
    { agrees := hcinv.agrees
      v₀_mem := Finset.mem_singleton_self v
      V_cur_sub_comp := fun _ h ↦ (Finset.mem_singleton.mp h) ▸ self_mem_componentFinset σ v
      torusDist_cur := fun h hh ↦ by
        rw [mem_vertexHalfEdges.mp hh, ProbabilityTheory.torusDist_self]
      torusDist_next := fun _ h ↦ by simp at h }

theorem StubCompInv.rolloverGen {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {v₀ : CompartmentVertex d k m}
    {st : StubState deg} (hcinv : StubCompInv σ v₀ st) : StubCompInv σ v₀ st.rolloverGen := by
  rw [StubState.rolloverGen_def]; split_ifs
  · exact
      { agrees := hcinv.agrees
        v₀_mem := hcinv.v₀_mem
        V_cur_sub_comp := hcinv.V_cur_sub_comp
        torusDist_cur := hcinv.torusDist_next
        torusDist_next := fun _ hn ↦ by simp at hn }
  · exact hcinv

theorem StubClosedInv.rolloverGen {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {st : StubState deg}
    (hcl : StubClosedInv σ st) : StubClosedInv σ st.rolloverGen := by
  rw [StubState.rolloverGen_def]; split_ifs with h
  · exact
      { ab_empty := hcl.ab_empty
        V_seen_sub_cur := hcl.V_seen_sub_cur
        no_Q_escape := fun x hx hne ↦ by
          rcases hcl.no_Q_escape x hx hne with h1 | h2 | h3
          · exact .inl h1
          · simp [h.1] at h2
          · exact .inr (.inl h3) }
  · exact hcl

theorem StubCompInv.promoteNext {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {v₀ : CompartmentVertex d k m}
    {st : StubState deg} (hcinv : StubCompInv σ v₀ st) : StubCompInv σ v₀ st.promoteNext := by
  rw [StubState.promoteNext_def]
  exact
    { agrees := hcinv.agrees
      v₀_mem := hcinv.v₀_mem
      V_cur_sub_comp := hcinv.V_cur_sub_comp
      torusDist_cur := hcinv.torusDist_next
      torusDist_next := fun _ hn ↦ by simp at hn }

theorem StubCompInv.popQCurStep {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {v₀ : CompartmentVertex d k m} {st : StubState deg}
    (hinv : StubInv st) (hcinv : StubCompInv σ v₀ st) :
    StubCompInv σ v₀ (popQCurStep σ st) := by
  have hσ : Function.Involutive σ := (isAllowedPartialMatching_iff.mp hallow).1
  cases hQ : st.Q_cur with
  | nil => simpa [popQCurStep_def, hQ] using hcinv
  | cons h' rest =>
    have hh'_mem : h' ∈ st.Q_cur := hQ ▸ List.mem_cons_self
    have hagr' : AgreesOn (insert h' (insert (σ h') st.A))
        (fun x ↦ if x = h' then σ h' else if x = σ h' then h' else st.f x) σ := by
      rw [agreesOn_iff]; intro x hx; simp only [Finset.mem_insert] at hx
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2, hσ h']
      · exact agreesOn_iff.mp hcinv.agrees x (by simpa [h1, h2] using hx)
    have hdist_u : σ h' ≠ h' → ProbabilityTheory.torusLeeDist v₀.1 (σ h').1.1 ≤ st.gen + 1 :=
      fun hne ↦ (ProbabilityTheory.torusDist_triangle v₀.1 h'.1.1 (σ h').1.1).trans
        (Nat.add_le_add (hcinv.torusDist_cur h' hh'_mem)
          (areAllowedCompartments_iff.mp ((isAllowedPartialMatching_iff.mp hallow).2 h' hne)))
    have hmem_rest {x} (hx : x ∈ rest) : x ∈ st.Q_cur := hQ ▸ List.mem_cons_of_mem _ hx
    rw [popQCurStep_def, hQ]; dsimp only
    split_ifs with hfresh
    · refine
        { agrees := hagr'
          v₀_mem := Finset.mem_insert_of_mem hcinv.v₀_mem
          V_cur_sub_comp := Finset.insert_subset_iff.mpr ⟨?_, hcinv.V_cur_sub_comp⟩
          torusDist_cur := fun x hx ↦ hcinv.torusDist_cur x (hmem_rest hx)
          torusDist_next := fun x hx ↦ by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hcinv.torusDist_next x h1
            · rw [(mem_vertexHalfEdgesOther.mp h2).1]; exact hdist_u hfresh.1 }
      have hh'c := hcinv.V_cur_sub_comp (hinv.Q_cur_in_V_cur h' hh'_mem)
      obtain ⟨_, he⟩ := (toCompartmentGraph_adj_of_involutive hσ _ _).mpr ⟨h', hfresh.1, rfl, rfl⟩
      exact mem_componentFinset.mpr ((mem_componentFinset.mp hh'c).trans he.reachable)
    · refine
        { agrees := hagr'
          v₀_mem := hcinv.v₀_mem
          V_cur_sub_comp := hcinv.V_cur_sub_comp
          torusDist_cur := fun x hx ↦
            hcinv.torusDist_cur x (hmem_rest (List.mem_of_mem_erase hx))
          torusDist_next := fun x hx ↦ hcinv.torusDist_next x (List.mem_of_mem_erase hx) }

theorem StubClosedInv.popQCurStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {st : StubState deg} (hinv : StubInv st) (hcl : StubClosedInv σ st) :
    StubClosedInv σ (popQCurStep σ st) := by
  cases hQ : st.Q_cur with
  | nil => simpa [popQCurStep_def, hQ] using hcl
  | cons h' rest =>
    have hh'_mem : h' ∈ st.Q_cur := hQ ▸ List.mem_cons_self
    rw [popQCurStep_def, hQ]; dsimp only
    split_ifs with hfresh
    · refine
        { ab_empty := hcl.ab_empty
          V_seen_sub_cur := Finset.insert_subset_insert _ hcl.V_seen_sub_cur
          no_Q_escape := fun x hx hne ↦ by
            simp only [Finset.mem_insert] at hx
            rcases hx with hxu | hx_old
            · by_cases hxσ : x = σ h'
              · subst hxσ; rw [hσ h']
                exact .inl (Finset.mem_insert_of_mem (hinv.Q_cur_in_V_cur h' hh'_mem))
              · exact .inr (.inr (List.mem_append.mpr (.inr
                  (mem_vertexHalfEdgesOther.mpr ⟨hxu, hxσ⟩))))
            · rcases hcl.no_Q_escape x hx_old hne with h1 | h2 | h3
              · exact .inl (Finset.mem_insert_of_mem h1)
              · rw [hQ, List.mem_cons] at h2
                rcases h2 with rfl | hr
                · exact .inl (Finset.mem_insert_self _ _)
                · exact .inr (.inl hr)
              · exact .inr (.inr (List.mem_append.mpr (.inl h3))) }
    · refine
        { ab_empty := by simp [hcl.ab_empty]
          V_seen_sub_cur := hcl.V_seen_sub_cur
          no_Q_escape := fun x hx hne ↦ by
            rcases hcl.no_Q_escape x hx hne with h1 | h2 | h3
            · exact .inl h1
            · rw [hQ, List.mem_cons] at h2
              rcases h2 with rfl | hr
              · rcases not_and_or.mp hfresh with h1 | h2
                · rw [not_not.mp h1] at hne; exact (hne rfl).elim
                · exact .inl (hcl.V_seen_sub_cur (not_not.mp h2))
              · by_cases hxu : x = σ h'
                · subst hxu; rw [hσ h']
                  exact .inl (hinv.Q_cur_in_V_cur h' hh'_mem)
                · exact .inr (.inl ((List.mem_erase_of_ne hxu).mpr hr))
            · by_cases hxu : x = σ h'
              · subst hxu; rw [hσ h']
                exact .inl (hinv.Q_cur_in_V_cur h' hh'_mem)
              · exact .inr (.inr ((List.mem_erase_of_ne hxu).mpr h3)) }

theorem StubCompInv.stubStep {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {v₀ : CompartmentVertex d k m} {st : StubState deg}
    (hinv : StubInv st) (hcinv : StubCompInv σ v₀ st) :
    StubCompInv σ v₀ (stubStep σ st) := by
  rw [stubStep_def]
  exact StubCompInv.popQCurStep hallow hinv.rolloverGen hcinv.rolloverGen

theorem StubClosedInv.stubStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {st : StubState deg} (hinv : StubInv st) (hcl : StubClosedInv σ st) :
    StubClosedInv σ (stubStep σ st) := by
  rw [stubStep_def]
  exact StubClosedInv.popQCurStep hσ hinv.rolloverGen hcl.rolloverGen

theorem StubInv.runSteps {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    (n : ℕ) (stop : StubState deg → Bool) {st : StubState deg}
    (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) :
    StubInv (runSteps n stop σ st) ∧
      AgreesOn (runSteps n stop σ st).A (runSteps n stop σ st).f σ := by
  induction n generalizing st with
  | zero => rw [runSteps_zero]; exact ⟨hinv, hagr⟩
  | succ n ih =>
    rw [runSteps_succ]; split_ifs
    · exact ih hinv hagr
    · exact ih (hinv.stubStep hσ hagr) (agreesOn_stubStep_of_agreesOn hσ hagr)

theorem StubCompInv.runSteps {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {v₀ : CompartmentVertex d k m} (n : ℕ) (stop : StubState deg → Bool) {st : StubState deg}
    (hinv : StubInv st) (hcinv : StubCompInv σ v₀ st) :
    StubCompInv σ v₀ (runSteps n stop σ st) := by
  induction n generalizing st with
  | zero => rw [runSteps_zero]; exact hcinv
  | succ n ih =>
    rw [runSteps_succ]; split_ifs
    · exact ih hinv hcinv
    · exact ih (hinv.stubStep (isAllowedPartialMatching_iff.mp hallow).1 hcinv.agrees)
        (hcinv.stubStep hallow hinv)

theorem StubClosedInv.runSteps {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    (n : ℕ) (stop : StubState deg → Bool) {st : StubState deg}
    (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) (hcl : StubClosedInv σ st) :
    StubClosedInv σ (runSteps n stop σ st) := by
  induction n generalizing st with
  | zero => rw [runSteps_zero]; exact hcl
  | succ n ih =>
    rw [runSteps_succ]; split_ifs
    · exact ih hinv hagr hcl
    · exact ih (hinv.stubStep hσ hagr) (agreesOn_stubStep_of_agreesOn hσ hagr)
        (hcl.stubStep hσ hinv)

theorem StubInv.runGenSteps {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    (n : ℕ) (stop : StubState deg → Bool) {st : StubState deg}
    (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) :
    StubInv (runGenSteps n stop σ st) ∧
      AgreesOn (runGenSteps n stop σ st).A (runGenSteps n stop σ st).f σ := by
  induction n generalizing st with
  | zero => rw [runGenSteps_zero]; exact ⟨hinv, hagr⟩
  | succ n ih =>
    rw [runGenSteps_succ]; split_ifs
    · exact ih hinv hagr
    · exact ih (hinv.popQCurStep hσ hagr) (agreesOn_popQCurStep_of_agreesOn hσ hagr)

theorem StubCompInv.runGenSteps {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {v₀ : CompartmentVertex d k m} (n : ℕ) (stop : StubState deg → Bool) {st : StubState deg}
    (hinv : StubInv st) (hcinv : StubCompInv σ v₀ st) :
    StubCompInv σ v₀ (runGenSteps n stop σ st) := by
  induction n generalizing st with
  | zero => rw [runGenSteps_zero]; exact hcinv
  | succ n ih =>
    rw [runGenSteps_succ]; split_ifs
    · exact ih hinv hcinv
    · exact ih (hinv.popQCurStep (isAllowedPartialMatching_iff.mp hallow).1 hcinv.agrees)
        (hcinv.popQCurStep hallow hinv)

/-- When `StubCompInv` and `StubClosedInv` hold and `totalQueue = 0`, `st.V_cur` equals the
entire connected component `componentFinset σ v₀`. -/
theorem componentFinset_eq_V_cur_of_empty {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : Function.Involutive σ) {v₀ : CompartmentVertex d k m} {st : StubState deg}
    (hcinv : StubCompInv σ v₀ st) (hcl : StubClosedInv σ st) (hq : st.totalQueue = 0) :
    st.V_cur = componentFinset σ v₀ := by
  have hQc : st.Q_cur = [] :=
    List.eq_nil_of_length_eq_zero (by rw [StubState.totalQueue_def] at hq; omega)
  have hQn : st.Q_next = [] :=
    List.eq_nil_of_length_eq_zero (by rw [StubState.totalQueue_def] at hq; omega)
  refine Finset.Subset.antisymm hcinv.V_cur_sub_comp fun w hw ↦ ?_
  have hclosed : ∀ x y, x ∈ st.V_cur → (toCompartmentGraph σ).Adj x y → y ∈ st.V_cur := by
    intro x y hx hadj
    obtain ⟨h, hne, rfl, hy⟩ := (toCompartmentGraph_adj_of_involutive hσ x y).mp hadj
    rcases hcl.no_Q_escape h hx hne with h1 | h2 | h3
    · exact hy ▸ h1
    · simp [hQc] at h2
    · simp [hQn] at h3
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (mem_componentFinset.mp hw)
  have hwalk : ∀ {u z}, (toCompartmentGraph σ).Walk u z → u ∈ st.V_cur → z ∈ st.V_cur := by
    intro u z q hu
    induction q with
    | nil => exact hu
    | cons _ hl _ ih => exact ih (hclosed _ _ hu ⟨_, hl⟩)
  exact hwalk p hcinv.v₀_mem

/-! ### 2. Monotonicity, Cardinality Bounds, and Half-Edge / Degree Budget Control -/

theorem A_subset_popQCurStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    st.A ⊆ (popQCurStep σ st).A := by
  cases hQ : st.Q_cur with
  | nil => simp [popQCurStep_def, hQ]
  | cons h' rest =>
    rw [popQCurStep_def, hQ]; dsimp only
    split_ifs <;> exact fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)

theorem V_seen_subset_popQCurStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    st.V_seen ⊆ (popQCurStep σ st).V_seen := by
  cases hQ : st.Q_cur with
  | nil => simp [popQCurStep_def, hQ]
  | cons h' rest => rw [popQCurStep_def, hQ]; dsimp only; split_ifs <;> simp

theorem V_cur_subset_popQCurStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    st.V_cur ⊆ (popQCurStep σ st).V_cur := by
  cases hQ : st.Q_cur with
  | nil => simp [popQCurStep_def, hQ]
  | cons h' rest => rw [popQCurStep_def, hQ]; dsimp only; split_ifs <;> simp

theorem card_A_sdiff_popQCurStep_le {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    #((popQCurStep σ st).A \ st.A) ≤ 2 := by
  cases hQ : st.Q_cur with
  | nil => simp [popQCurStep_def, hQ]
  | cons h' rest =>
    rw [popQCurStep_def, hQ]; dsimp only
    have hle : insert h' (insert (σ h') st.A) \ st.A ⊆ {h', σ h'} := fun x hx ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    split_ifs <;> exact (Finset.card_le_card hle).trans Finset.card_le_two

theorem card_V_seen_sdiff_popQCurStep_le {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    #((popQCurStep σ st).V_seen \ st.V_seen) ≤ 1 := by
  cases hQ : st.Q_cur with
  | nil => simp [popQCurStep_def, hQ]
  | cons h' rest =>
    rw [popQCurStep_def, hQ]; dsimp only; split_ifs
    · exact (Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        exact hx.1.resolve_right hx.2).trans_eq (Finset.card_singleton _)
    · simp

theorem card_V_cur_sdiff_popQCurStep_le {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    #((popQCurStep σ st).V_cur \ st.V_cur) ≤ 1 := by
  cases hQ : st.Q_cur with
  | nil => simp [popQCurStep_def, hQ]
  | cons h' rest =>
    rw [popQCurStep_def, hQ]; dsimp only; split_ifs
    · exact (Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        exact hx.1.resolve_right hx.2).trans_eq (Finset.card_singleton _)
    · simp

theorem gen_popQCurStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    (popQCurStep σ st).gen = st.gen := by
  cases hQ : st.Q_cur with
  | nil => simp [popQCurStep_def, hQ]
  | cons h' rest => rw [popQCurStep_def, hQ]; dsimp only; split_ifs <;> rfl

theorem gen_stubStep_le {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    (stubStep σ st).gen ≤ st.gen + 1 := by
  rw [stubStep_def, gen_popQCurStep, StubState.rolloverGen_def]
  split_ifs
  · dsimp only; omega
  · omega

private lemma finset_card_sdiff_le {α : Type*} [DecidableEq α] (X Y Z : Finset α) (_hXY : X ⊆ Y) :
    #(Z \ X) ≤ #(Z \ Y) + #(Y \ X) :=
  (Finset.card_le_card fun a ha ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_union] at ha ⊢
    by_cases haY : a ∈ Y
    · exact .inr ⟨haY, ha.2⟩
    · exact .inl ⟨ha.1, haY⟩).trans (Finset.card_union_le _ _)

private lemma run_bounds_aux {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (step : StubState deg → StubState deg)
    (hA_sub : ∀ s, s.A ⊆ (step s).A) (hVs_sub : ∀ s, s.V_seen ⊆ (step s).V_seen)
    (hVc_sub : ∀ s, s.V_cur ⊆ (step s).V_cur)
    (hA_card : ∀ s, #((step s).A \ s.A) ≤ 2)
    (hVs_card : ∀ s, #((step s).V_seen \ s.V_seen) ≤ 1)
    (hVc_card : ∀ s, #((step s).V_cur \ s.V_cur) ≤ 1)
    {dg : ℕ} (hgen : ∀ s, (step s).gen ≤ s.gen + dg) (n : ℕ) (st : StubState deg) :
    st.A ⊆ (step^[n] st).A ∧ st.V_seen ⊆ (step^[n] st).V_seen ∧
      st.V_cur ⊆ (step^[n] st).V_cur ∧ #((step^[n] st).A \ st.A) ≤ 2 * n ∧
      #((step^[n] st).V_seen \ st.V_seen) ≤ n ∧ #((step^[n] st).V_cur \ st.V_cur) ≤ n ∧
      (step^[n] st).gen ≤ st.gen + dg * n := by
  induction n generalizing st with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (step st)
    have hAd := finset_card_sdiff_le st.A (step st).A (step^[n] (step st)).A (hA_sub st)
    have hVsd := finset_card_sdiff_le st.V_seen (step st).V_seen (step^[n] (step st)).V_seen
      (hVs_sub st)
    have hVcd := finset_card_sdiff_le st.V_cur (step st).V_cur (step^[n] (step st)).V_cur
      (hVc_sub st)
    have hAc := hA_card st
    have hVsc := hVs_card st
    have hVcc := hVc_card st
    have hgc := hgen st
    refine ⟨(hA_sub st).trans h1, (hVs_sub st).trans h2, (hVc_sub st).trans h3,
      by omega, by omega, by omega, h7.trans (by rw [Nat.mul_succ]; omega)⟩

theorem runSteps_bounds {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) :
    let st' := runSteps n stop σ st
    st.A ⊆ st'.A ∧ st.V_seen ⊆ st'.V_seen ∧ st.V_cur ⊆ st'.V_cur ∧
      #(st'.A \ st.A) ≤ 2 * n ∧ #(st'.V_seen \ st.V_seen) ≤ n ∧ #(st'.V_cur \ st.V_cur) ≤ n ∧
      st'.gen ≤ st.gen + n := by
  have h1 := run_bounds_aux (fun s ↦ if stop s then s else stubStep σ s)
    (fun s ↦ by
      split_ifs
      · exact Finset.Subset.rfl
      · rw [stubStep_def]
        exact (by rw [StubState.rolloverGen_def]; split_ifs <;> exact Finset.Subset.rfl :
          s.A ⊆ s.rolloverGen.A).trans (A_subset_popQCurStep σ _))
    (fun s ↦ by
      split_ifs
      · exact Finset.Subset.rfl
      · rw [stubStep_def]
        exact (by rw [StubState.rolloverGen_def]; split_ifs <;> exact Finset.Subset.rfl :
          s.V_seen ⊆ s.rolloverGen.V_seen).trans (V_seen_subset_popQCurStep σ _))
    (fun s ↦ by
      split_ifs
      · exact Finset.Subset.rfl
      · rw [stubStep_def]
        exact (by rw [StubState.rolloverGen_def]; split_ifs <;> exact Finset.Subset.rfl :
          s.V_cur ⊆ s.rolloverGen.V_cur).trans (V_cur_subset_popQCurStep σ _))
    (fun s ↦ by
      split_ifs
      · simp
      · rw [stubStep_def]
        exact (by rw [StubState.rolloverGen_def]; split_ifs <;>
          exact card_A_sdiff_popQCurStep_le σ _))
    (fun s ↦ by
      split_ifs
      · simp
      · rw [stubStep_def]
        exact (by rw [StubState.rolloverGen_def]; split_ifs <;>
          exact card_V_seen_sdiff_popQCurStep_le σ _))
    (fun s ↦ by
      split_ifs
      · simp
      · rw [stubStep_def]
        exact (by rw [StubState.rolloverGen_def]; split_ifs <;>
          exact card_V_cur_sdiff_popQCurStep_le σ _))
    (dg := 1) (fun s ↦ by
      split_ifs
      · omega
      · exact gen_stubStep_le σ s) n st
  simpa [runSteps_def] using h1

theorem runGenSteps_bounds {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) :
    let st' := runGenSteps n stop σ st
    st.A ⊆ st'.A ∧ st.V_seen ⊆ st'.V_seen ∧ st.V_cur ⊆ st'.V_cur ∧
      #(st'.A \ st.A) ≤ 2 * n ∧ #(st'.V_seen \ st.V_seen) ≤ n ∧ #(st'.V_cur \ st.V_cur) ≤ n ∧
      st'.gen ≤ st.gen := by
  have h1 := run_bounds_aux (fun s ↦ if stop s then s else popQCurStep σ s)
    (fun s ↦ by
      split_ifs
      · exact Finset.Subset.rfl
      · exact A_subset_popQCurStep σ s)
    (fun s ↦ by
      split_ifs
      · exact Finset.Subset.rfl
      · exact V_seen_subset_popQCurStep σ s)
    (fun s ↦ by
      split_ifs
      · exact Finset.Subset.rfl
      · exact V_cur_subset_popQCurStep σ s)
    (fun s ↦ by
      split_ifs
      · simp
      · exact card_A_sdiff_popQCurStep_le σ s)
    (fun s ↦ by
      split_ifs
      · simp
      · exact card_V_seen_sdiff_popQCurStep_le σ s)
    (fun s ↦ by
      split_ifs
      · simp
      · exact card_V_cur_sdiff_popQCurStep_le σ s)
    (dg := 0) (fun s ↦ by
      split_ifs
      · omega
      · have := gen_popQCurStep σ s; omega) n st
  simpa [runGenSteps_def] using h1

private lemma runGenSteps_of_stop {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {n : ℕ} {stop : StubState deg → Bool} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {st : StubState deg} (hs : stop st = true) :
    runGenSteps n stop σ st = st := by
  induction n with
  | zero => exact runGenSteps_zero stop σ st
  | succ n ih => rw [runGenSteps_succ]; simp only [hs, ↓reduceIte]; exact ih

theorem runGenSteps_Q_cur_empty_or_stop {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {n : ℕ} (stop : StubState deg → Bool) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) (hle : st.Q_cur.length ≤ n) :
    stop (runGenSteps n stop σ st) = true ∨ (runGenSteps n stop σ st).Q_cur = [] := by
  induction n generalizing st with
  | zero =>
    have h0 : st.Q_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact .inr (by rw [runGenSteps_zero]; exact h0)
  | succ n ih =>
    rw [runGenSteps_succ]; by_cases hs : stop st = true
    · exact .inl (by simp only [hs, ↓reduceIte, runGenSteps_of_stop hs])
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases hQ : st.Q_cur with
      | nil => exact ih (popQCurStep σ st) (by simp [popQCurStep_def, hQ])
      | cons h' rest =>
        have hlen : (popQCurStep σ st).Q_cur.length ≤ n := by
          rw [popQCurStep_def, hQ]; dsimp only
          have hr : rest.length ≤ n := by rw [hQ, List.length_cons] at hle; omega
          split_ifs
          · exact hr
          · exact List.length_erase_le.trans hr
        exact ih (popQCurStep σ st) hlen

theorem card_A_filter_comp_le_of_stubInv {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {st : StubState deg} (hinv : StubInv st)
    (c : CompartmentIdx d k) :
    #(st.A.filter (·.1.1 = c)) ≤
      ∑ x ∈ (compartmentFinset d k m c).filter (· ∈ st.V_seen), deg x := by
  have hsub : st.A.filter (·.1.1 = c) ⊆
      (((compartmentFinset d k m c).filter (· ∈ st.V_seen)).sigma
        (fun x ↦ (Finset.univ : Finset (Fin (deg x))))).map
        ⟨fun p ↦ ⟨p.1, p.2⟩, fun ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ h ↦ by cases h; rfl⟩ := by
    intro h hh; obtain ⟨hA, hc⟩ := Finset.mem_filter.mp hh
    have hV := (hinv.halfEdges_eq h).mpr (.inl hA)
    exact Finset.mem_map.mpr ⟨⟨h.1, h.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_compartmentFinset.mpr hc, hV⟩, Finset.mem_univ _⟩, rfl⟩
  refine (Finset.card_le_card hsub).trans ?_; rw [Finset.card_map, Finset.card_sigma]; simp

end Papers.arxiv_2108_04112
