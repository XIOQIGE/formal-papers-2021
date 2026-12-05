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

public import Papers.arxiv_2108_04112.FiberMartingale

/-!
# Indexed Balanced-Fiber Supermartingales, Attempt Closure, and Phase Step Integrals

This module extracts the core building blocks for the local exploration phase bounds in
Section 4.1 (``, L869–981) of Ivan Kryven and Rik Versendaal,
*Giant component in the configuration model under geometric constraints* (`arXiv:2108.04112`),
under standard Lean axioms:

1. **Finite-horizon indexed balanced-fiber supermartingale**: `balSet_supermartingale_steps`,
   together with queue/cardinality step helpers and `integral_balSet_le_of_nonneg_weight`.
2. **Multi-attempt component-closure invariant**: `AttemptClosureInv` and
   `componentFinset_eq_or_hit_of_empty`, tracking component boundaries relative to any prior vertex
   set `V_init`.
3. **One-step Phase 1 / Phase 2 conditional integrals**: `phase_step_integrals` for `W_s`, `W_q`,
   and `W_v`.

## Main declarations

- `Papers.arxiv_2108_04112.balSet_supermartingale_steps`
- `Papers.arxiv_2108_04112.AttemptClosureInv`
- `Papers.arxiv_2108_04112.componentFinset_eq_or_hit_of_empty`
- `Papers.arxiv_2108_04112.phase_step_integrals`
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

/-! ### 1. Finite-Horizon Indexed Supermartingale and Queue/Size Helpers -/

section IndexedSupermartingale

/-- Finite-horizon indexed backward-shifted supermartingale bound on balanced fibers. -/
theorem balSet_supermartingale_steps {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {θ c_step : ℝ} (hc_nn : 0 ≤ c_step) (N : ℕ)
    (step : Equiv.Perm (SimpleGraph.HalfEdge deg) → StubState deg → StubState deg)
    (W : ℕ → StubState deg → ℝ) (P_inv : ℕ → StubState deg → Prop)
    (hP_step : ∀ j < N, ∀ σ st, P_inv j st → IsMacroBalancedMatching deg θ σ →
      AgreesOn st.A st.f σ → P_inv (j + 1) (step σ st))
    (hA_step : ∀ j < N, ∀ σ st, P_inv j st → IsMacroBalancedMatching deg θ σ →
      AgreesOn st.A st.f σ → st.A ⊆ (step σ st).A ∧ AgreesOn st.A st.f (step σ st).f ∧
      AgreesOn (step σ st).A (step σ st).f σ ∧
      (∀ σ', IsMacroBalancedMatching deg θ σ' → AgreesOn (step σ st).A (step σ st).f σ' →
        step σ' st = step σ st))
    (hstep_int : ∀ j < N, ∀ st : StubState deg, P_inv j st →
      ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}).Nonempty →
      ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ},
        W (j + 1) (step σ st) ∂(compartmentModelMeasure deg) ≤
        c_step * W j st * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}) :
    ∀ (r t₀ : ℕ), t₀ + r ≤ N → ∀ st : StubState deg, P_inv t₀ st →
      ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ},
        W (t₀ + r) ((fun s ↦ step σ s)^[r] st) ∂(compartmentModelMeasure deg) ≤
        c_step ^ r * W t₀ st * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ} := by
  let μ := compartmentModelMeasure deg
  intro r; induction r with
  | zero =>
    intro t₀ _ st _
    simp only [Nat.add_zero, Function.iterate_zero, id_eq, pow_zero, one_mul, setIntegral_const,
      smul_eq_mul, Measure.real]
    exact le_of_eq (mul_comm _ _)
  | succ r ih =>
    intro t₀ hle st hPst
    have ht₀ : t₀ < N := by omega
    let E := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}
    by_cases hE_ne : E.Nonempty
    · obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition (θ := θ) (A₀ := st.A) (f₀ := st.f)
        (fun σ ↦ step σ st)
        (fun σ h1 h2 ↦ (hA_step t₀ ht₀ σ st hPst h1 h2).1)
        (fun σ h1 h2 ↦ (hA_step t₀ ht₀ σ st hPst h1 h2).2.1)
        (fun σ h1 h2 ↦ (hA_step t₀ ht₀ σ st hPst h1 h2).2.2.1)
        (fun σ h1 h2 ↦ (hA_step t₀ ht₀ σ st hPst h1 h2).2.2.2)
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
        exact ih (t₀ + 1) (by omega) (step σ₀ st) (hP_step t₀ ht₀ σ₀ st hPst hσ₀1 hσ₀2)
      rw [hLHS]; refine hsum_le.trans (hRHS_step ▸ ?_)
      exact (mul_le_mul_of_nonneg_left (hstep_int t₀ ht₀ st hPst hE_ne)
        (pow_nonneg hc_nn r)).trans_eq (by rw [pow_succ']; ring)
    · change ∫ σ in E, W (t₀ + (r + 1)) ((fun s ↦ step σ s)^[r + 1] st) ∂μ ≤
        c_step ^ (r + 1) * W t₀ st * μ.real E
      have hE_empty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE_ne
      rw [hE_empty, setIntegral_empty, measureReal_empty, mul_zero]

theorem rolloverGen_Q_cur_nonempty_of_totalQueue_pos {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {st : StubState deg} (hq : 0 < st.totalQueue) :
    st.rolloverGen.Q_cur ≠ [] := by
  rw [StubState.rolloverGen_def]
  by_cases hQ : st.Q_cur = []
  · have hQn : st.Q_next ≠ [] := by
      intro h0; rw [StubState.totalQueue_def, hQ, h0] at hq; simp at hq
    simp [hQ, hQn]
  · simp [hQ]

theorem card_V_cur_popQCurStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {st : StubState deg} (hinv : StubInv st)
    {h' : SimpleGraph.HalfEdge deg} {rest : List (SimpleGraph.HalfEdge deg)}
    (hQ : st.Q_cur = h' :: rest) :
    #(popQCurStep σ st).V_cur =
      if σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen then #st.V_cur + 1 else #st.V_cur := by
  rw [popQCurStep_def, hQ]; dsimp only
  split_ifs with hfresh
  · exact Finset.card_insert_of_notMem (fun hm ↦ hfresh.2 (hinv.V_cur_sub hm))
  · rfl

theorem stubStep_agrees_bundle {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ} {θ : ℝ}
    (stop : StubState deg → Bool) {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : Function.Involutive σ) {st : StubState deg} (hinv : StubInv st)
    (hagr : AgreesOn st.A st.f σ) :
    let step := fun σ s ↦ if stop s then s else stubStep σ s
    st.A ⊆ (step σ st).A ∧ AgreesOn st.A st.f (step σ st).f ∧
      AgreesOn (step σ st).A (step σ st).f σ ∧
      (∀ σ', IsMacroBalancedMatching deg θ σ' → AgreesOn (step σ st).A (step σ st).f σ' →
        step σ' st = step σ st) := by
  intro step
  by_cases hs : stop st = true
  · have hstep : ∀ σ', step σ' st = st := fun σ' ↦ by simp [step, hs]
    rw [hstep σ]
    exact ⟨Finset.Subset.rfl, agreesOn_iff.mpr fun _ _ ↦ rfl, hagr,
      fun σ' _ _ ↦ hstep σ'⟩
  · dsimp only [step]
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    have hsub : st.A ⊆ (stubStep σ st).A := by
      rw [stubStep_def]; simpa [StubState.rolloverGen_A] using
        A_subset_popQCurStep σ st.rolloverGen
    refine ⟨hsub, agreesOn_old_stubStep hσ hinv hagr, agreesOn_stubStep_of_agreesOn hσ hagr,
      fun σ' _ hagr' ↦ ?_⟩
    exact stubStep_congr_of_agreesOn Finset.Subset.rfl
      (agreesOn_stubStep_of_agreesOn hσ hagr) hagr'

theorem integral_balSet_le_of_nonneg_weight {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ}
    {E : Set (Equiv.Perm (SimpleGraph.HalfEdge deg))}
    (S : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)))
    {W : Equiv.Perm (SimpleGraph.HalfEdge deg) → ℝ}
    {th : ℝ} (hth : 0 < th) (hnn : ∀ σ ∈ E, 0 ≤ W σ) (hle : ∀ σ ∈ E ∩ S, th ≤ W σ) :
    (compartmentModelMeasure deg).real (E ∩ S) ≤
      (∫ σ in E, W σ ∂(compartmentModelMeasure deg)) / th := by
  let μ := compartmentModelMeasure deg
  have hint : IntegrableOn W E μ := Integrable.of_finite.integrableOn
  have h1 : th * μ.real (E ∩ S) = ∫ _σ in E ∩ S, th ∂μ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have h2 : ∫ _σ in E ∩ S, th ∂μ ≤ ∫ σ in E ∩ S, W σ ∂μ :=
    setIntegral_mono_on Integrable.of_finite.integrableOn (hint.mono_set Set.inter_subset_left)
      MeasurableSet.of_discrete fun σ hσ ↦ hle σ hσ
  have h3 : ∫ σ in E ∩ S, W σ ∂μ ≤ ∫ σ in E, W σ ∂μ :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem MeasurableSet.of_discrete hnn)
      (Eventually.of_forall fun _ hσ ↦ hσ.1)
  exact (le_div_iff₀ hth).mpr ((mul_comm _ th).trans_le (h1.trans_le (h2.trans h3)))

end IndexedSupermartingale

/-! ### 2. Attempt-Closure Invariant (Single-Attempt and Multi-Attempt Safe) -/

section AttemptClosure

/-- Component-closure invariant for one BFS attempt relative to a prior vertex set `V_init`.
Preserves `st.V_cur ∪ V_init` coverage of `st.V_seen` and ensures any edge leaving `st.V_cur`
either enters `V_init` or remains in `st.Q_cur ∪ st.Q_next`. -/
structure AttemptClosureInv {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (V_init : Finset (CompartmentVertex d k m))
    (st : StubState deg) : Prop where
  V_init_sub : V_init ⊆ st.V_seen
  V_seen_sub : st.V_seen ⊆ st.V_cur ∪ V_init
  V_cur_disj : Disjoint st.V_cur V_init
  no_Q_escape : ∀ h : SimpleGraph.HalfEdge deg, h.1 ∈ st.V_cur → σ h ≠ h →
    (σ h).1 ∈ st.V_cur ∨ (σ h).1 ∈ V_init ∨ h ∈ st.Q_cur ∨ h ∈ st.Q_next

theorem AttemptClosureInv.init {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (v₀ : CompartmentVertex d k m) :
    AttemptClosureInv σ ∅ (StubState.init deg v₀) := by
  rw [StubState.init_def]
  exact
    { V_init_sub := Finset.empty_subset _
      V_seen_sub := Finset.Subset.rfl
      V_cur_disj := Finset.disjoint_empty_right _
      no_Q_escape := fun h hh _ ↦ .inr (.inr (.inl (by simpa using Finset.mem_singleton.mp hh))) }

theorem AttemptClosureInv.nextAttempt {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) {st : StubState deg}
    {v : CompartmentVertex d k m} (hv : v ∉ st.V_seen) :
    AttemptClosureInv σ st.V_seen (st.nextAttempt v) := by
  rw [StubState.nextAttempt_def]
  exact
    { V_init_sub := Finset.subset_insert _ _
      V_seen_sub := fun x hx ↦ by simpa using hx
      V_cur_disj := Finset.disjoint_singleton_left.mpr hv
      no_Q_escape := fun h hh _ ↦ .inr (.inr (.inl (by simpa using Finset.mem_singleton.mp hh))) }

theorem AttemptClosureInv.rolloverGen {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {V_init : Finset (CompartmentVertex d k m)}
    {st : StubState deg} (hcl : AttemptClosureInv σ V_init st) :
    AttemptClosureInv σ V_init st.rolloverGen := by
  rw [StubState.rolloverGen_def]; split_ifs with h
  · exact
      { V_init_sub := hcl.V_init_sub
        V_seen_sub := hcl.V_seen_sub
        V_cur_disj := hcl.V_cur_disj
        no_Q_escape := fun x hx hne ↦ by
          rcases hcl.no_Q_escape x hx hne with h1 | h2 | h3 | h4
          · exact .inl h1
          · exact .inr (.inl h2)
          · simp [h.1] at h3
          · exact .inr (.inr (.inl h4)) }
  · exact hcl

theorem AttemptClosureInv.popQCurStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {V_init : Finset (CompartmentVertex d k m)} {st : StubState deg}
    (hinv : StubInv st) (hcl : AttemptClosureInv σ V_init st) :
    AttemptClosureInv σ V_init (popQCurStep σ st) := by
  cases hQ : st.Q_cur with
  | nil => simpa [popQCurStep_def, hQ] using hcl
  | cons h' rest =>
    have hh'_mem : h' ∈ st.Q_cur := hQ ▸ List.mem_cons_self
    rw [popQCurStep_def, hQ]; dsimp only
    split_ifs with hfresh
    · have hu_not_init : (σ h').1 ∉ V_init := fun hm ↦ hfresh.2 (hcl.V_init_sub hm)
      refine
        { V_init_sub := hcl.V_init_sub.trans (Finset.subset_insert _ _)
          V_seen_sub := fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
            rcases hx with rfl | hx'
            · exact .inl (.inl rfl)
            · rcases Finset.mem_union.mp (hcl.V_seen_sub hx') with h1 | h2
              · exact .inl (.inr h1)
              · exact .inr h2
          V_cur_disj := Finset.disjoint_insert_left.mpr ⟨hu_not_init, hcl.V_cur_disj⟩
          no_Q_escape := fun x hx hne ↦ by
            simp only [Finset.mem_insert] at hx
            rcases hx with hxu | hx_old
            · by_cases hxσ : x = σ h'
              · subst hxσ; rw [hσ h']
                exact .inl (Finset.mem_insert_of_mem (hinv.Q_cur_in_V_cur h' hh'_mem))
              · exact .inr (.inr (.inr (List.mem_append.mpr (.inr
                  (mem_vertexHalfEdgesOther.mpr ⟨hxu, hxσ⟩)))))
            · rcases hcl.no_Q_escape x hx_old hne with h1 | h2 | h3 | h4
              · exact .inl (Finset.mem_insert_of_mem h1)
              · exact .inr (.inl h2)
              · rw [hQ, List.mem_cons] at h3
                rcases h3 with rfl | hr
                · exact .inl (Finset.mem_insert_self _ _)
                · exact .inr (.inr (.inl hr))
              · exact .inr (.inr (.inr (List.mem_append.mpr (.inl h4)))) }
    · refine
        { V_init_sub := hcl.V_init_sub
          V_seen_sub := hcl.V_seen_sub
          V_cur_disj := hcl.V_cur_disj
          no_Q_escape := fun x hx hne ↦ by
            rcases hcl.no_Q_escape x hx hne with h1 | h2 | h3 | h4
            · exact .inl h1
            · exact .inr (.inl h2)
            · rw [hQ, List.mem_cons] at h3
              rcases h3 with rfl | hr
              · rcases not_and_or.mp hfresh with h1 | h2
                · rw [not_not.mp h1] at hne; exact (hne rfl).elim
                · rcases Finset.mem_union.mp (hcl.V_seen_sub (not_not.mp h2)) with hcur | hinit
                  · exact .inl hcur
                  · exact .inr (.inl hinit)
              · by_cases hxu : x = σ h'
                · subst hxu; rw [hσ h']
                  exact .inl (hinv.Q_cur_in_V_cur h' hh'_mem)
                · exact .inr (.inr (.inl ((List.mem_erase_of_ne hxu).mpr hr)))
            · by_cases hxu : x = σ h'
              · subst hxu; rw [hσ h']
                exact .inl (hinv.Q_cur_in_V_cur h' hh'_mem)
              · exact .inr (.inr (.inr ((List.mem_erase_of_ne hxu).mpr h4))) }

theorem AttemptClosureInv.stubStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {V_init : Finset (CompartmentVertex d k m)} {st : StubState deg}
    (hinv : StubInv st) (hcl : AttemptClosureInv σ V_init st) :
    AttemptClosureInv σ V_init (stubStep σ st) := by
  rw [stubStep_def]
  exact AttemptClosureInv.popQCurStep hσ hinv.rolloverGen hcl.rolloverGen

theorem AttemptClosureInv.runSteps {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {V_init : Finset (CompartmentVertex d k m)} (n : ℕ) (stop : StubState deg → Bool)
    {st : StubState deg} (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ)
    (hcl : AttemptClosureInv σ V_init st) :
    AttemptClosureInv σ V_init (runSteps n stop σ st) := by
  induction n generalizing st with
  | zero => rw [runSteps_zero]; exact hcl
  | succ n ih =>
    rw [runSteps_succ]; split_ifs
    · exact ih hinv hagr hcl
    · exact ih (hinv.stubStep hσ hagr) (agreesOn_stubStep_of_agreesOn hσ hagr)
        (hcl.stubStep hσ hinv)

/-- If an attempt satisfying `StubCompInv` and `AttemptClosureInv` halts with `totalQueue = 0`,
then either `st.V_cur = componentFinset σ v₀`, or `componentFinset σ v₀` hits `V_init`. -/
theorem componentFinset_eq_or_hit_of_empty {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : Function.Involutive σ) {V_init : Finset (CompartmentVertex d k m)}
    {v₀ : CompartmentVertex d k m} {st : StubState deg}
    (hcinv : StubCompInv σ v₀ st) (hcl : AttemptClosureInv σ V_init st)
    (hq : st.totalQueue = 0) :
    st.V_cur = componentFinset σ v₀ ∨ (∃ y ∈ V_init, y ∈ componentFinset σ v₀) := by
  by_cases hhit : ∃ x ∈ st.V_cur, ∃ y ∈ V_init, (toCompartmentGraph σ).Adj x y
  · obtain ⟨x, hx, y, hy, _, he⟩ := hhit
    have hxy : y ∈ componentFinset σ v₀ := mem_componentFinset.mpr
      ((mem_componentFinset.mp (hcinv.V_cur_sub_comp hx)).trans he.reachable)
    exact .inr ⟨y, hy, hxy⟩
  · push Not at hhit
    have hQc : st.Q_cur = [] :=
      List.eq_nil_of_length_eq_zero (by rw [StubState.totalQueue_def] at hq; omega)
    have hQn : st.Q_next = [] :=
      List.eq_nil_of_length_eq_zero (by rw [StubState.totalQueue_def] at hq; omega)
    refine .inl (Finset.Subset.antisymm hcinv.V_cur_sub_comp fun w hw ↦ ?_)
    have hclosed : ∀ x y, x ∈ st.V_cur → (toCompartmentGraph σ).Adj x y → y ∈ st.V_cur := by
      intro x y hx hadj
      obtain ⟨h, hne, rfl, hy⟩ := (toCompartmentGraph_adj_of_involutive hσ x y).mp hadj
      rcases hcl.no_Q_escape h hx hne with h1 | h2 | h3 | h4
      · exact hy ▸ h1
      · exact (hhit _ hx _ (hy ▸ h2) hadj).elim
      · simp [hQc] at h3
      · simp [hQn] at h4
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (mem_componentFinset.mp hw)
    have hwalk : ∀ {u z}, (toCompartmentGraph σ).Walk u z → u ∈ st.V_cur → z ∈ st.V_cur := by
      intro u z q hu
      induction q with
      | nil => exact hu
      | cons _ hl _ ih => exact ih (hclosed _ _ hu ⟨_, hl⟩)
    exact hwalk p hcinv.v₀_mem

end AttemptClosure

/-! ### 3. One-Step Conditional Supermartingale Bounds for `W_s`, `W_q`, `W_v` -/

section PhaseStepIntegrals

theorem card_A_filter_le_of_V_seen_cap {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {δ_exp ε_A : ℝ}
    (hdeg_sub : ∀ c S, S ⊆ compartmentFinset d k m c → (#S : ℝ) ≤ δ_exp * (m : ℝ) →
      ∑ x ∈ S, (deg x : ℝ) ≤ ε_A * (m : ℝ))
    {st : StubState deg} (hinv : StubInv st)
    (hV : ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) :
    ∀ c, (#(st.A.filter (·.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ) := fun c ↦ by
  have hle1 : (#(st.A.filter (·.1.1 = c)) : ℝ) ≤
      ∑ x ∈ (compartmentFinset d k m c).filter (· ∈ st.V_seen), (deg x : ℝ) := by
    exact_mod_cast card_A_filter_comp_le_of_stubInv hinv c
  have hcard : #((compartmentFinset d k m c).filter (· ∈ st.V_seen)) =
      #(st.V_seen.filter (·.1 = c)) := by
    congr 1; ext x; simp [Finset.mem_filter, mem_compartmentFinset, and_comm]
  exact hle1.trans (hdeg_sub c _ (Finset.filter_subset _ _) (hcard ▸ hV c))

/-- Conditional supermartingale step bounds on a balanced fiber for `W_s`, `W_q`, and `W_v`. -/
theorem phase_step_integrals {d k m B_max : ℕ} [NeZero k]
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
    {st : StubState deg} (hinv : StubInv st)
    (hV : ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) :
    let μ := compartmentModelMeasure deg
    let E := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}
    let step := fun σ s ↦ if decide (s.totalQueue = 0) then s else stubStep σ s
    let W_s := fun s : StubState deg ↦
      if s.totalQueue = 0 then (0 : ℝ) else s_step ^ (s.totalQueue : ℤ)
    let W_q := fun s : StubState deg ↦ q_root ^ (s.totalQueue : ℤ)
    let W_v := fun s : StubState deg ↦
      if s.totalQueue = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ (#s.V_cur)
    (∫ σ in E, W_s (step σ st) ∂μ ≤ ρ_step * W_s st * μ.real E) ∧
      (∫ σ in E, W_q (step σ st) ∂μ ≤ 1 * W_q st * μ.real E) ∧
      (∫ σ in E, W_v (step σ st) ∂μ ≤ (9 / 16 : ℝ) * W_v st * μ.real E) := by
  intro μ E step W_s W_q W_v
  have hA_cap := card_A_filter_le_of_V_seen_cap hdeg_sub hinv hV
  by_cases hq0 : st.totalQueue = 0
  · have hst : ∀ σ, step σ st = st := fun σ ↦ by simp [step, hq0]
    simp only [hst, setIntegral_const, smul_eq_mul, Measure.real]
    refine ⟨?_, ?_, ?_⟩
    · simp [W_s, hq0]
    · simp [W_q, hq0]
    · simp [W_v, hq0]
  have hq_pos : 0 < st.totalQueue := Nat.pos_of_ne_zero hq0
  have hst_ne : ∀ σ, step σ st = stubStep σ st := fun σ ↦ by simp [step, hq0]
  simp_rw [hst_ne]
  let st_r := st.rolloverGen
  have hinv_r : StubInv st_r := hinv.rolloverGen
  have hQr_ne : st_r.Q_cur ≠ [] := rolloverGen_Q_cur_nonempty_of_totalQueue_pos hq_pos
  obtain ⟨h', rest, hQr⟩ := List.exists_cons_of_ne_nil hQr_ne
  have hh'_un : h' ∈ unexposedComp st_r.A h'.1.1 := mem_unexposedComp.mpr
    ⟨rfl, hinv_r.A_disj_Q_cur h' (hQr ▸ List.mem_cons_self)⟩
  have hAr_eq : st_r.A = st.A := StubState.rolloverGen_A st
  have hfr_eq : st_r.f = st.f := StubState.rolloverGen_f st
  have hVr_eq : st_r.V_seen = st.V_seen := by
    dsimp only [st_r]; rw [StubState.rolloverGen_def]; split_ifs <;> rfl
  have hVcr_eq : st_r.V_cur = st.V_cur := by
    dsimp only [st_r]; rw [StubState.rolloverGen_def]; split_ifs <;> rfl
  have hEr_eq : {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st_r.A st_r.f σ} = E := by
    simp only [hAr_eq, hfr_eq, E]
  obtain ⟨hcoll, hsm⟩ := hloc h'.1.1 st_r.A st_r.f st_r.V_seen h' hinv_r.f_closed
    (by simpa [hAr_eq] using hA_cap) (by simpa [hVr_eq] using hV) hh'_un
  rw [hEr_eq] at hcoll hsm
  have hs0 : 0 < s_step := hq.1.trans hs.1
  have hs1 : s_step ≤ 1 := hs.2.le
  refine ⟨?_, ?_, ?_⟩
  · have hWs_le (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
        W_s (stubStep σ st) ≤ W_s st * s_step ^ stepDelta deg σ st.A st.V_seen B_max h' := by
      rw [stubStep_def]
      change W_s (popQCurStep σ st_r) ≤ _
      dsimp only [W_s]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq0]
      split_ifs with h0
      · exact mul_nonneg (zpow_nonneg hs0.le _) (zpow_nonneg hs0.le _)
      · have hge : (st_r.totalQueue : ℤ) + stepDelta deg σ st_r.A st_r.V_seen B_max h' ≤
            ((popQCurStep σ st_r).totalQueue : ℤ) := totalQueue_popQCurStep_ge σ hinv_r hQr B_max
        rw [StubState.rolloverGen_totalQueue, hAr_eq, hVr_eq] at hge
        have hrp := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (Int.cast_le.mpr hge)
        rw [Real.rpow_intCast, Real.rpow_intCast, zpow_add₀ hs0.ne'] at hrp
        exact hrp
    have hsm_s := hsm s_step (Set.mem_insert_of_mem _ rfl)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs.1.ne', hAr_eq, hVr_eq] at hsm_s
    calc ∫ σ in E, W_s (stubStep σ st) ∂μ
        ≤ ∫ σ in E, W_s st * s_step ^ stepDelta deg σ st.A st.V_seen B_max h' ∂μ :=
          setIntegral_mono_on Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
            MeasurableSet.of_discrete fun σ _ ↦ hWs_le σ
      _ = W_s st * ∫ σ in E, s_step ^ stepDelta deg σ st.A st.V_seen B_max h' ∂μ :=
          integral_const_mul _ _
      _ ≤ W_s st * (ρ_step * μ.real E) :=
          mul_le_mul_of_nonneg_left hsm_s (by
            dsimp [W_s]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq0]; exact zpow_nonneg hs0.le _)
      _ = ρ_step * W_s st * μ.real E := by ring
  · have hWq_le (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
        W_q (stubStep σ st) ≤ W_q st * q_root ^ stepDelta deg σ st.A st.V_seen B_max h' := by
      rw [stubStep_def]
      change W_q (popQCurStep σ st_r) ≤ _
      dsimp only [W_q]
      have hge : (st_r.totalQueue : ℤ) + stepDelta deg σ st_r.A st_r.V_seen B_max h' ≤
          ((popQCurStep σ st_r).totalQueue : ℤ) := totalQueue_popQCurStep_ge σ hinv_r hQr B_max
      rw [StubState.rolloverGen_totalQueue, hAr_eq, hVr_eq] at hge
      have hrp := Real.rpow_le_rpow_of_exponent_ge hq.1 hq.2.le (Int.cast_le.mpr hge)
      rw [Real.rpow_intCast, Real.rpow_intCast, zpow_add₀ hq.1.ne'] at hrp
      exact hrp
    have hsm_q := hsm q_root (Set.mem_insert _ _)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hAr_eq, hVr_eq] at hsm_q
    calc ∫ σ in E, W_q (stubStep σ st) ∂μ
        ≤ ∫ σ in E, W_q st * q_root ^ stepDelta deg σ st.A st.V_seen B_max h' ∂μ :=
          setIntegral_mono_on Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
            MeasurableSet.of_discrete fun σ _ ↦ hWq_le σ
      _ = W_q st * ∫ σ in E, q_root ^ stepDelta deg σ st.A st.V_seen B_max h' ∂μ :=
          integral_const_mul _ _
      _ ≤ W_q st * (1 * μ.real E) :=
          mul_le_mul_of_nonneg_left hsm_q (by dsimp [W_q]; exact zpow_nonneg hq.1.le _)
      _ = 1 * W_q st * μ.real E := by ring
  · let C_set : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
      {σ | σ h' = h' ∨ (σ h').1 ∈ st_r.V_seen}
    have hWv_le (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
        W_v (stubStep σ st) ≤ (1 / 2 : ℝ) ^ (#st.V_cur) *
          ((1 / 2 : ℝ) + C_set.indicator (fun _ ↦ (1 / 2 : ℝ)) σ) := by
      rw [stubStep_def]
      change W_v (popQCurStep σ st_r) ≤ _
      dsimp only [W_v]
      split_ifs with h0
      · refine mul_nonneg (by positivity) (add_nonneg (by norm_num) ?_)
        exact Set.indicator_nonneg (s := C_set) (f := fun _ ↦ (1 / 2 : ℝ))
          (fun _ _ ↦ by norm_num) σ
      · rw [card_V_cur_popQCurStep hinv_r hQr, hVcr_eq]
        by_cases hfresh : σ h' ≠ h' ∧ (σ h').1 ∉ st_r.V_seen
        · have hnc : σ ∉ C_set := fun h ↦ h.elim hfresh.1 hfresh.2
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hfresh h, Set.indicator_of_notMem hnc]
          rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (#st.V_cur)]
        · have hc : σ ∈ C_set := not_and_or.mp hfresh |>.imp not_not.mp not_not.mp
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfresh, Set.indicator_of_mem hc]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (#st.V_cur)]
    have hint_C : ∫ σ in E, ((1 / 2 : ℝ) + C_set.indicator (fun _ ↦ (1 / 2 : ℝ)) σ) ∂μ ≤
        (9 / 16 : ℝ) * μ.real E := by
      rw [integral_add Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn,
        setIntegral_const, smul_eq_mul, Measure.real,
        integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
        Measure.real, Measure.restrict_apply MeasurableSet.of_discrete, Set.inter_comm _ E,
        ← Measure.real, ← Measure.real]
      nlinarith [hcoll, hεc.2, measureReal_nonneg (μ := μ) (s := E)]
    calc ∫ σ in E, W_v (stubStep σ st) ∂μ
        ≤ ∫ σ in E, (1 / 2 : ℝ) ^ (#st.V_cur) *
            ((1 / 2 : ℝ) + C_set.indicator (fun _ ↦ (1 / 2 : ℝ)) σ) ∂μ :=
          setIntegral_mono_on Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
            MeasurableSet.of_discrete fun σ _ ↦ hWv_le σ
      _ = (1 / 2 : ℝ) ^ (#st.V_cur) *
            ∫ σ in E, ((1 / 2 : ℝ) + C_set.indicator (fun _ ↦ (1 / 2 : ℝ)) σ) ∂μ :=
          integral_const_mul _ _
      _ ≤ (1 / 2 : ℝ) ^ (#st.V_cur) * ((9 / 16 : ℝ) * μ.real E) :=
          mul_le_mul_of_nonneg_left hint_C (by positivity)
      _ = (9 / 16 : ℝ) * W_v st * μ.real E := by
          dsimp [W_v]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq0]; ring

end PhaseStepIntegrals

end Papers.arxiv_2108_04112
