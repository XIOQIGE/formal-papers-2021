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

public import Papers.arxiv_2108_04112.StubInvariants

/-!
# Queue Drift, Fiber Determinism, and Balanced-Fiber Supermartingales

This module collects:
1. Queue-size and exponential-potential drift inequalities (`totalQueue_popQCurStep_ge`,
   `phi_popQCurStep_ge`).
2. Partial-matching fiber determinism (`popQCurStep_congr_of_agreesOn`,
   `stubStep_congr_of_agreesOn`, `runSteps_congr_of_agreesOn`, `runGenSteps_congr_of_agreesOn`)
   and prefix agreement preservation (`agreesOn_runSteps_of_agreesOn`,
   `agreesOn_runGenSteps_of_agreesOn`).
3. Generic finite disjoint fiber decomposition (`balSet_fiber_partition`,
   `balSet_fiber_measureReal_eq_sum`) and backward-shifted inductive supermartingale theorem
   (`balSet_supermartingale_iterate`).
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal

/-! ### 1. Queue Drift Inequalities -/

private lemma list_length_erase_ge {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    l.length ≤ (l.erase a).length + 1 := by
  by_cases h : a ∈ l
  · rw [List.length_erase_of_mem h]; omega
  · rw [List.erase_of_not_mem h]; omega

theorem totalQueue_popQCurStep_ge {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) {st : StubState deg} (hinv : StubInv st)
    {h' : SimpleGraph.HalfEdge deg} {rest : List (SimpleGraph.HalfEdge deg)}
    (hQ : st.Q_cur = h' :: rest) (B_max : ℕ) :
    ((st.totalQueue : ℤ) + stepDelta deg σ st.A st.V_seen B_max h') ≤
      ((popQCurStep σ st).totalQueue : ℤ) := by
  have hdisj : Disjoint rest.toFinset st.Q_next.toFinset := Finset.disjoint_left.mpr fun x h1 h2 ↦
    hinv.Q_cur_disj_next x (hQ ▸ List.mem_cons_of_mem _ (List.mem_toFinset.mp h1))
      (List.mem_toFinset.mp h2)
  rw [popQCurStep_def, hQ]; dsimp only
  rw [stepDelta_def, stepOffspring_def, StubState.totalQueue_def, StubState.totalQueue_def]
  split_ifs with hfresh
  · simp only [List.length_append, length_vertexHalfEdgesOther, hQ, List.length_cons]
    have hmin : min (deg (σ h').1 - 1) B_max ≤ deg (σ h').1 - 1 := min_le_left _ _
    omega
  · simp only [hQ, List.length_cons]
    by_cases hu_rest : σ h' ∈ rest
    · have hu_next : σ h' ∉ st.Q_next := fun h ↦
        Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hu_rest) (List.mem_toFinset.mpr h)
      rw [List.length_erase_of_mem hu_rest, List.erase_of_not_mem hu_next]; omega
    · rw [List.erase_of_not_mem hu_rest]
      have := list_length_erase_ge st.Q_next (σ h'); omega

theorem phi_popQCurStep_ge {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) {st : StubState deg} (hinv : StubInv st)
    {h' : SimpleGraph.HalfEdge deg} {rest : List (SimpleGraph.HalfEdge deg)}
    (hQ : st.Q_cur = h' :: rest) (B_max : ℕ) {η' : ℝ} (_hη1 : 1 ≤ η') (hη32 : η' ≤ 3 / 2) :
    (if σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen then
      (stepOffspring deg σ st.A st.V_seen B_max h' : ℝ) - η' else -3) ≤
      (((popQCurStep σ st).Q_next.length : ℝ) + η' * ((popQCurStep σ st).Q_cur.length : ℝ)) -
        ((st.Q_next.length : ℝ) + η' * (st.Q_cur.length : ℝ)) := by
  have hdisj : Disjoint rest.toFinset st.Q_next.toFinset := Finset.disjoint_left.mpr fun x h1 h2 ↦
    hinv.Q_cur_disj_next x (hQ ▸ List.mem_cons_of_mem _ (List.mem_toFinset.mp h1))
      (List.mem_toFinset.mp h2)
  rw [popQCurStep_def, hQ]; dsimp only
  split_ifs with hfresh
  · rw [stepOffspring_def, ite_eq_left_iff.mpr fun h ↦ (h hfresh).elim]
    simp only [List.length_append, length_vertexHalfEdgesOther, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    have hmin : ((min (deg (σ h').1 - 1) B_max : ℕ) : ℝ) ≤ ((deg (σ h').1 - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (min_le_left _ _)
    linarith
  · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases hu_rest : σ h' ∈ rest
    · have hu_next : σ h' ∉ st.Q_next := fun h ↦
        Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hu_rest) (List.mem_toFinset.mpr h)
      have h1 : 1 ≤ rest.length := List.length_pos_of_mem hu_rest
      rw [List.erase_of_not_mem hu_next, List.length_erase_of_mem hu_rest, Nat.cast_sub h1,
        Nat.cast_one]
      nlinarith [_hη1, hη32]
    · rw [List.erase_of_not_mem hu_rest]
      by_cases hu_next : σ h' ∈ st.Q_next
      · have h1 : 1 ≤ st.Q_next.length := List.length_pos_of_mem hu_next
        rw [List.length_erase_of_mem hu_next, Nat.cast_sub h1, Nat.cast_one]
        nlinarith [_hη1, hη32]
      · rw [List.erase_of_not_mem hu_next]; nlinarith [_hη1, hη32]

/-! ### 2. Partial-Matching Fiber Determinism -/

theorem popQCurStep_congr_of_agreesOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)} {st : StubState deg}
    {A_tot : Finset (SimpleGraph.HalfEdge deg)}
    {f_tot : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg}
    (hsub : (popQCurStep σ st).A ⊆ A_tot)
    (hagr : AgreesOn A_tot f_tot σ) (hagr' : AgreesOn A_tot f_tot σ') :
    popQCurStep σ' st = popQCurStep σ st := by
  cases hQ : st.Q_cur with
  | nil => simp [popQCurStep_def, hQ]
  | cons h' rest =>
    have hh'_mem : h' ∈ (popQCurStep σ st).A := by
      rw [popQCurStep_def, hQ]; dsimp only
      split_ifs <;> exact Finset.mem_insert_self _ _
    have hσeq : σ' h' = σ h' :=
      (agreesOn_iff.mp hagr' h' (hsub hh'_mem)).trans (agreesOn_iff.mp hagr h' (hsub hh'_mem)).symm
    simp only [popQCurStep_def, hQ, hσeq]

theorem stubStep_congr_of_agreesOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)} {st : StubState deg}
    {A_tot : Finset (SimpleGraph.HalfEdge deg)}
    {f_tot : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg}
    (hsub : (stubStep σ st).A ⊆ A_tot)
    (hagr : AgreesOn A_tot f_tot σ) (hagr' : AgreesOn A_tot f_tot σ') :
    stubStep σ' st = stubStep σ st := by
  rw [stubStep_def, stubStep_def]
  exact popQCurStep_congr_of_agreesOn (by simpa [stubStep_def] using hsub) hagr hagr'

theorem runSteps_congr_of_agreesOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {st : StubState deg}
    (hagr : AgreesOn (runSteps n stop σ st).A (runSteps n stop σ st).f σ)
    (hagr' : AgreesOn (runSteps n stop σ st).A (runSteps n stop σ st).f σ') :
    runSteps n stop σ' st = runSteps n stop σ st := by
  let A_tot := (runSteps n stop σ st).A
  let f_tot := (runSteps n stop σ st).f
  change AgreesOn A_tot f_tot σ at hagr
  change AgreesOn A_tot f_tot σ' at hagr'
  have haux : ∀ k st₀, (runSteps k stop σ st₀).A ⊆ A_tot →
      AgreesOn A_tot f_tot σ → AgreesOn A_tot f_tot σ' →
      runSteps k stop σ' st₀ = runSteps k stop σ st₀ := by
    intro k; induction k with
    | zero => intro st₀ _ _ _; rw [runSteps_zero, runSteps_zero]
    | succ k ih =>
      intro st₀ hsub_k ha ha'
      rw [runSteps_succ, runSteps_succ]; split_ifs with hs
      · exact ih st₀ (by simpa [runSteps_succ, hs] using hsub_k) ha ha'
      · have hsub_next : (runSteps k stop σ (stubStep σ st₀)).A ⊆ A_tot := by
          simpa [runSteps_succ, hs] using hsub_k
        have hstep_sub : (stubStep σ st₀).A ⊆ A_tot :=
          (runSteps_bounds k stop σ (stubStep σ st₀)).1.trans hsub_next
        rw [stubStep_congr_of_agreesOn hstep_sub ha ha']
        exact ih (stubStep σ st₀) hsub_next ha ha'
  exact haux n st Finset.Subset.rfl hagr hagr'

theorem runGenSteps_congr_of_agreesOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {st : StubState deg}
    (hagr : AgreesOn (runGenSteps n stop σ st).A (runGenSteps n stop σ st).f σ)
    (hagr' : AgreesOn (runGenSteps n stop σ st).A (runGenSteps n stop σ st).f σ') :
    runGenSteps n stop σ' st = runGenSteps n stop σ st := by
  let A_tot := (runGenSteps n stop σ st).A
  let f_tot := (runGenSteps n stop σ st).f
  have haux : ∀ k st₀, (runGenSteps k stop σ st₀).A ⊆ A_tot →
      AgreesOn A_tot f_tot σ → AgreesOn A_tot f_tot σ' →
      runGenSteps k stop σ' st₀ = runGenSteps k stop σ st₀ := by
    intro k; induction k with
    | zero => intro st₀ _ _ _; rw [runGenSteps_zero, runGenSteps_zero]
    | succ k ih =>
      intro st₀ hsub_k ha ha'
      rw [runGenSteps_succ, runGenSteps_succ]; split_ifs with hs
      · exact ih st₀ (by simpa [runGenSteps_succ, hs] using hsub_k) ha ha'
      · have hsub_next : (runGenSteps k stop σ (popQCurStep σ st₀)).A ⊆ A_tot := by
          simpa [runGenSteps_succ, hs] using hsub_k
        have hstep_sub : (popQCurStep σ st₀).A ⊆ A_tot :=
          (runGenSteps_bounds k stop σ (popQCurStep σ st₀)).1.trans hsub_next
        rw [popQCurStep_congr_of_agreesOn hstep_sub ha ha']
        exact ih (popQCurStep σ st₀) hsub_next ha ha'
  exact haux n st Finset.Subset.rfl hagr hagr'

private lemma notMem_A_of_invol {α : Type*} {A : Finset α} {f σ : α → α}
    (hinv : Function.Involutive σ) (hagr : AgreesOn A f σ) (hf : ∀ x ∈ A, f x ∈ A)
    {h' : α} (hh' : h' ∉ A) : σ h' ∉ A := fun hm ↦
  hh' (((hinv h').symm.trans (agreesOn_iff.mp hagr (σ h') hm)) ▸ hf (σ h') hm)

theorem agreesOn_old_popQCurStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {st : StubState deg} (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) :
    AgreesOn st.A st.f (popQCurStep σ st).f := by
  cases hQ : st.Q_cur with
  | nil => simp [popQCurStep_def, hQ, agreesOn_iff]
  | cons h' rest =>
    have hh'_not_A : h' ∉ st.A := hinv.A_disj_Q_cur h' (hQ ▸ List.mem_cons_self)
    have hu_not_A : σ h' ∉ st.A := notMem_A_of_invol hσ hagr hinv.f_closed hh'_not_A
    rw [popQCurStep_def, hQ]; dsimp only
    split_ifs <;> exact agreesOn_iff.mpr fun x hx ↦ by
      simp [show x ≠ h' from fun e ↦ hh'_not_A (e ▸ hx),
        show x ≠ σ h' from fun e ↦ hu_not_A (e ▸ hx)]

theorem agreesOn_old_stubStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {st : StubState deg} (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) :
    AgreesOn st.A st.f (stubStep σ st).f := by
  rw [stubStep_def]
  have h1 := agreesOn_old_popQCurStep hσ hinv.rolloverGen
    (by rw [StubState.rolloverGen_A, StubState.rolloverGen_f]; exact hagr)
  simpa using h1

theorem agreesOn_runSteps_of_agreesOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    (n : ℕ) (stop : StubState deg → Bool) {st : StubState deg}
    (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) :
    AgreesOn st.A st.f (runSteps n stop σ st).f := by
  induction n generalizing st with
  | zero => rw [runSteps_zero]; exact agreesOn_iff.mpr fun _ _ ↦ rfl
  | succ n ih =>
    rw [runSteps_succ]; split_ifs with hs
    · exact ih hinv hagr
    · exact agreesOn_iff.mpr fun x hx ↦
        (agreesOn_iff.mp (ih (hinv.stubStep hσ hagr) (agreesOn_stubStep_of_agreesOn hσ hagr)) x
          (by
            have hs1 : st.A ⊆ (stubStep σ st).A := by
              rw [stubStep_def]
              simpa using A_subset_popQCurStep σ st.rolloverGen
            exact hs1 hx)).trans (agreesOn_iff.mp (agreesOn_old_stubStep hσ hinv hagr) x hx)

theorem agreesOn_runGenSteps_of_agreesOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    (n : ℕ) (stop : StubState deg → Bool) {st : StubState deg}
    (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) :
    AgreesOn st.A st.f (runGenSteps n stop σ st).f := by
  induction n generalizing st with
  | zero => rw [runGenSteps_zero]; exact agreesOn_iff.mpr fun _ _ ↦ rfl
  | succ n ih =>
    rw [runGenSteps_succ]; split_ifs with hs
    · exact ih hinv hagr
    · exact agreesOn_iff.mpr fun x hx ↦
        (agreesOn_iff.mp (ih (hinv.popQCurStep hσ hagr)
          (agreesOn_popQCurStep_of_agreesOn hσ hagr)) x
          (A_subset_popQCurStep σ st hx)).trans
          (agreesOn_iff.mp (agreesOn_old_popQCurStep hσ hinv hagr) x hx)

/-! ### 3. Generic Balanced-Fiber Decomposition and Inductive Supermartingales -/

section FiberPartition

variable {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}

/-- Finite disjoint fiber partition for any deterministic `StubState`-valued exploration map on a
balanced fiber. -/
theorem balSet_fiber_partition {θ : ℝ} {A₀ : Finset (SimpleGraph.HalfEdge deg)}
    {f₀ : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg}
    (F : Equiv.Perm (SimpleGraph.HalfEdge deg) → StubState deg)
    (hsub : ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn A₀ f₀ σ → A₀ ⊆ (F σ).A)
    (hagr0 : ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn A₀ f₀ σ → AgreesOn A₀ f₀ (F σ).f)
    (hagr : ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn A₀ f₀ σ →
      AgreesOn (F σ).A (F σ).f σ)
    (hdet : ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn A₀ f₀ σ → ∀ σ',
      IsMacroBalancedMatching deg θ σ' → AgreesOn (F σ).A (F σ).f σ' → F σ' = F σ) :
    ∃ (I : Finset (StubState deg)),
      (∀ st ∈ I, (∃ σ, IsMacroBalancedMatching deg θ σ ∧ AgreesOn A₀ f₀ σ ∧ F σ = st) ∧
        A₀ ⊆ st.A ∧ AgreesOn A₀ f₀ st.f ∧
        ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}).Nonempty ∧
        (∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn st.A st.f σ → F σ = st)) ∧
      (↑I : Set (StubState deg)).PairwiseDisjoint
        (fun st ↦ {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}) ∧
      {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A₀ f₀ σ} =
        ⋃ st ∈ I, {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ} := by
  classical
  let E₀ : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
    {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A₀ f₀ σ}
  let I : Finset (StubState deg) := (Finset.univ.filter (· ∈ E₀)).image F
  refine ⟨I, fun st hst ↦ ?_, fun st₁ h1 st₂ h2 hne ↦ ?_, ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hst
    have hσE : σ ∈ E₀ := (Finset.mem_filter.mp hσ).2
    exact ⟨⟨σ, hσE.1, hσE.2, rfl⟩, hsub σ hσE.1 hσE.2, hagr0 σ hσE.1 hσE.2,
      ⟨σ, hσE.1, hagr σ hσE.1 hσE.2⟩, fun σ' h1 h2 ↦ hdet σ hσE.1 hσE.2 σ' h1 h2⟩
  · obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨σ₂, hσ₂, rfl⟩ := Finset.mem_image.mp h2
    have h1E := (Finset.mem_filter.mp hσ₁).2; have h2E := (Finset.mem_filter.mp hσ₂).2
    exact Set.disjoint_left.mpr fun σ' h1' h2' ↦ hne <|
      (hdet σ₁ h1E.1 h1E.2 σ' h1'.1 h1'.2).symm.trans (hdet σ₂ h2E.1 h2E.2 σ' h2'.1 h2'.2)
  · ext σ; simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    refine ⟨fun hσ ↦ ?_, fun ⟨st, hst, hσ⟩ ↦ ?_⟩
    · exact ⟨F σ, Finset.mem_image_of_mem F (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩),
        hσ.1, hagr σ hσ.1 hσ.2⟩
    · obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hst
      have hσ₀E := (Finset.mem_filter.mp hσ₀).2
      exact ⟨hσ.1, agreesOn_iff.mpr fun h hh ↦
        (agreesOn_iff.mp hσ.2 h (hsub σ₀ hσ₀E.1 hσ₀E.2 hh)).trans
          (agreesOn_iff.mp (hagr0 σ₀ hσ₀E.1 hσ₀E.2) h hh)⟩

/-- Measure additivity over the disjoint fiber partition from `balSet_fiber_partition`. -/
theorem balSet_fiber_measureReal_eq_sum {θ : ℝ} {A₀ : Finset (SimpleGraph.HalfEdge deg)}
    {f₀ : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg}
    (F : Equiv.Perm (SimpleGraph.HalfEdge deg) → StubState deg)
    (hsub : ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn A₀ f₀ σ → A₀ ⊆ (F σ).A)
    (hagr0 : ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn A₀ f₀ σ → AgreesOn A₀ f₀ (F σ).f)
    (hagr : ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn A₀ f₀ σ →
      AgreesOn (F σ).A (F σ).f σ)
    (hdet : ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn A₀ f₀ σ → ∀ σ',
      IsMacroBalancedMatching deg θ σ' → AgreesOn (F σ).A (F σ).f σ' → F σ' = F σ)
    (S : Set (Equiv.Perm (SimpleGraph.HalfEdge deg))) :
    ∃ I : Finset (StubState deg),
      (∀ st ∈ I, (∃ σ, IsMacroBalancedMatching deg θ σ ∧ AgreesOn A₀ f₀ σ ∧ F σ = st) ∧
        A₀ ⊆ st.A ∧ AgreesOn A₀ f₀ st.f ∧
        ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}).Nonempty ∧
        ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn st.A st.f σ → F σ = st) ∧
      (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A₀ f₀ σ} =
        ∑ st ∈ I, (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ} ∧
      (compartmentModelMeasure deg).real
          ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A₀ f₀ σ} ∩ S) =
        ∑ st ∈ I, (compartmentModelMeasure deg).real
          ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ} ∩ S) := by
  obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition F hsub hagr0 hagr hdet
  refine ⟨I, hI, ?_, ?_⟩
  · rw [hunion]
    exact measureReal_biUnion_finset hdisj (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
  · rw [hunion, Set.iUnion₂_inter]
    exact measureReal_biUnion_finset
      (fun s₁ hs₁ s₂ hs₂ hne ↦ (hdisj hs₁ hs₂ hne).mono Set.inter_subset_left
        Set.inter_subset_left)
      (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)

/-- Generic backward-shifted inductive supermartingale bound for any `runSteps`, `runGenSteps`,
or repeated-attempt iteration on a balanced fiber. -/
theorem balSet_supermartingale_iterate {θ c_step : ℝ} (hc_nn : 0 ≤ c_step)
    (step : Equiv.Perm (SimpleGraph.HalfEdge deg) → StubState deg → StubState deg)
    (W : ℕ → StubState deg → ℝ) (P_inv : StubState deg → Prop)
    (hP_step : ∀ σ st, P_inv st → IsMacroBalancedMatching deg θ σ → AgreesOn st.A st.f σ →
      P_inv (step σ st))
    (hA_step : ∀ σ st, P_inv st → IsMacroBalancedMatching deg θ σ → AgreesOn st.A st.f σ →
      st.A ⊆ (step σ st).A ∧ AgreesOn st.A st.f (step σ st).f ∧
      AgreesOn (step σ st).A (step σ st).f σ ∧
      (∀ σ', IsMacroBalancedMatching deg θ σ' → AgreesOn (step σ st).A (step σ st).f σ' →
        step σ' st = step σ st))
    (hstep_int : ∀ (t : ℕ) (st : StubState deg), P_inv st →
      ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}).Nonempty →
      ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ},
        W (t + 1) (step σ st) ∂(compartmentModelMeasure deg) ≤
        c_step * W t st * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}) :
    ∀ (r t₀ : ℕ) (st : StubState deg), P_inv st →
      ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ},
        W (t₀ + r) ((fun s ↦ step σ s)^[r] st) ∂(compartmentModelMeasure deg) ≤
        c_step ^ r * W t₀ st * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ} := by
  let μ := compartmentModelMeasure deg
  intro r; induction r with
  | zero =>
    intro t₀ st _
    simp only [Nat.add_zero, Function.iterate_zero, id_eq, pow_zero, one_mul, setIntegral_const,
      smul_eq_mul, Measure.real]
    exact le_of_eq (mul_comm _ _)
  | succ r ih =>
    intro t₀ st hPst
    let E := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}
    by_cases hE_ne : E.Nonempty
    · obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition (θ := θ) (A₀ := st.A) (f₀ := st.f)
        (fun σ ↦ step σ st)
        (fun σ h1 h2 ↦ (hA_step σ st hPst h1 h2).1)
        (fun σ h1 h2 ↦ (hA_step σ st hPst h1 h2).2.1)
        (fun σ h1 h2 ↦ (hA_step σ st hPst h1 h2).2.2.1)
        (fun σ h1 h2 ↦ (hA_step σ st hPst h1 h2).2.2.2)
      let E₁ (st₁ : StubState deg) := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st₁.A st₁.f σ}
      have hLHS : ∫ σ in E, W (t₀ + (r + 1)) ((fun s ↦ step σ s)^[r + 1] st) ∂μ =
          ∑ st₁ ∈ I, ∫ σ in E₁ st₁, W ((t₀ + 1) + r) ((fun s ↦ step σ s)^[r] st₁) ∂μ := by
        rw [show E = ⋃ st₁ ∈ I, E₁ st₁ from hunion,
          MeasureTheory.integral_biUnion_finset I (fun _ _ ↦ .of_discrete) hdisj
            fun _ _ ↦ Integrable.of_finite.integrableOn]
        refine Finset.sum_congr rfl fun st₁ hst₁ ↦
          setIntegral_congr_fun .of_discrete fun σ hσ ↦ ?_
        rw [Function.iterate_succ_apply, (hI st₁ hst₁).2.2.2.2 σ hσ.1 hσ.2,
          show t₀ + (r + 1) = (t₀ + 1) + r by omega]
      have hRHS_step : ∑ st₁ ∈ I, c_step ^ r * W (t₀ + 1) st₁ * μ.real (E₁ st₁) =
          c_step ^ r * ∫ σ in E, W (t₀ + 1) (step σ st) ∂μ := by
        rw [show E = ⋃ st₁ ∈ I, E₁ st₁ from hunion,
          MeasureTheory.integral_biUnion_finset I (fun _ _ ↦ .of_discrete) hdisj
            fun _ _ ↦ Integrable.of_finite.integrableOn, Finset.mul_sum]
        refine Finset.sum_congr rfl fun st₁ hst₁ ↦ ?_
        rw [setIntegral_congr_fun .of_discrete fun σ hσ ↦ by
            have hσ' : IsMacroBalancedMatching deg θ σ ∧ AgreesOn st₁.A st₁.f σ := hσ
            exact congrArg (W (t₀ + 1)) ((hI st₁ hst₁).2.2.2.2 σ hσ'.1 hσ'.2),
          setIntegral_const, smul_eq_mul]; ring
      have hsum_le : ∑ st₁ ∈ I, ∫ σ in E₁ st₁, W ((t₀ + 1) + r) ((fun s ↦ step σ s)^[r] st₁) ∂μ ≤
          ∑ st₁ ∈ I, c_step ^ r * W (t₀ + 1) st₁ * μ.real (E₁ st₁) := by
        refine Finset.sum_le_sum fun st₁ hst₁ ↦ ?_
        obtain ⟨⟨σ₀, hσ₀1, hσ₀2, rfl⟩, -, -, -, -⟩ := hI st₁ hst₁
        exact ih (t₀ + 1) (step σ₀ st) (hP_step σ₀ st hPst hσ₀1 hσ₀2)
      rw [hLHS]; refine hsum_le.trans (hRHS_step ▸ ?_)
      exact (mul_le_mul_of_nonneg_left (hstep_int t₀ st hPst hE_ne) (pow_nonneg hc_nn r)).trans_eq
        (by rw [pow_succ']; ring)
    · change ∫ σ in E, W (t₀ + (r + 1)) ((fun s ↦ step σ s)^[r + 1] st) ∂μ ≤
        c_step ^ (r + 1) * W t₀ st * μ.real E
      have hE_empty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE_ne
      rw [hE_empty, setIntegral_empty, measureReal_empty, mul_zero]

end FiberPartition

end Papers.arxiv_2108_04112
