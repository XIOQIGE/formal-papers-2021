module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112v2,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.SubtreeCoupling

/-!
# Vertex-Started Spread Exploration from a Prior State (`VertexSpread`)

This module establishes the deterministic closure invariants and two-scale conditional pair-merging
machinery underlying Section 4.2.2 (``, L1391–1484) and Section 4.3
(``, L1572–1621) of Ivan Kryven and Rik Versendaal, *Giant component
in the configuration model under geometric constraints* (`arXiv:2108.04112v2`), under standard
Lean axioms:

1. **Torus nearest-neighbor propagation and deterministic closure**:
   `torus_eq_of_forall_areAllowedCompartments`, `repeatExplore_V_seen_closed_or_comp`, and
   `localSpreadExplore_V_seen_and_A_spec`, showing that every vertex exposed during
   `localSpreadExplore` from `emptyStubState` either belongs to the seed component
   `componentFinset σ v₀` or lies in a closed union of failed attempts of size at most
   `R_att * (T₁ + 1)`.
2. **Vertex-started spread from a prior exploration state (`vertexSpreadFromState`)**: running
   Phase-1, seed-frontier growth, and critical-thinned subtree probes from any fresh vertex `x` on
   top of a paused `StubState`, with conditional failure bound `exists_vertexSpreadFromState_fiber`.

## Main declarations

- `Papers.arxiv_2108_04112.torus_eq_of_forall_areAllowedCompartments`
- `Papers.arxiv_2108_04112.localSpreadExplore_V_seen_and_A_spec`
- `Papers.arxiv_2108_04112.vertexSpreadFromState`
- `Papers.arxiv_2108_04112.exists_vertexSpreadFromState_fiber`
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

/-! ### 1. Torus nearest-neighbor connectivity and deterministic exploration closure -/

section DeterministicClosure

private lemma finset_sdiff_card_triangle {α : Type*} [DecidableEq α] (X Y Z : Finset α) :
    #(Z \ X) ≤ #(Z \ Y) + #(Y \ X) :=
  (Finset.card_le_card fun a ha ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_union] at ha ⊢
    by_cases haY : a ∈ Y
    · exact .inr ⟨haY, ha.2⟩
    · exact .inl ⟨ha.1, haY⟩).trans (Finset.card_union_le _ _)

/-- Any function on `CompartmentIdx d k` that is invariant across allowed nearest-neighbor
compartments (`AreAllowedCompartments i j`) is constant across the entire discrete torus. -/
theorem torus_eq_of_forall_areAllowedCompartments {d k : ℕ} [NeZero k] {α : Type*}
    {f : CompartmentIdx d k → α}
    (hstep : ∀ i j : CompartmentIdx d k, AreAllowedCompartments i j → f i = f j)
    (i : CompartmentIdx d k) :
    f i = f 0 := by
  have h1d : ∀ (g : CompartmentIdx d k) (r : Fin d) (m : ℕ),
      f (Function.update g r (m : ZMod k)) = f (Function.update g r 0) := by
    intro g r m
    induction m with
    | zero => simp
    | succ m ih =>
      refine (hstep _ _ ?_).trans ih
      rw [areAllowedCompartments_iff, ProbabilityTheory.torusLeeDist_def]
      have hother : ∀ s : Fin d, s ≠ r →
          ProbabilityTheory.torusCoordDist k
            (Function.update g r (((m + 1 : ℕ) : ZMod k)) s)
            (Function.update g r ((m : ℕ) : ZMod k) s) = 0 := fun s hs ↦ by
        simp [hs]
      rw [Finset.sum_eq_single r (fun s _ hs ↦ hother s hs) (by simp)]
      simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
      rw [ProbabilityTheory.torusCoordDist_def]
      have hsub1 : ((m : ZMod k) + 1) - (m : ZMod k) = 1 := by ring
      have hsub2 : (m : ZMod k) - ((m : ZMod k) + 1) = -1 := by ring
      have hval1 : (1 : ZMod k).val ≤ 1 := by
        rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)) with hk1 | hlt
        · subst hk1; exact (ZMod.val_lt _).le
        · have : Fact (1 < k) := ⟨hlt⟩
          rw [ZMod.val_one]
      rw [hsub1, hsub2]
      exact (min_le_left _ _).trans hval1
  have hpref : ∀ (n : ℕ) (hn : n ≤ d),
      f (fun r : Fin d ↦ if r.1 < n then (0 : ZMod k) else i r) = f i := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      let g : CompartmentIdx d k := fun r ↦ if r.1 < n then 0 else i r
      let r₀ : Fin d := ⟨n, hn⟩
      have heq1 : (fun r : Fin d ↦ if r.1 < n + 1 then (0 : ZMod k) else i r) =
          Function.update g r₀ 0 := by
        ext r; by_cases hr : r = r₀
        · subst hr; simp [r₀]
        · have hne : r.1 ≠ n := fun h ↦ hr (Fin.ext h)
          simp only [Function.update_of_ne hr, g]
          split_ifs with h1 h2
          · rfl
          · exfalso; omega
          · exfalso; omega
          · rfl
      have heq2 : g = Function.update g r₀ ((i r₀).val : ZMod k) := by
        ext r; by_cases hr : r = r₀
        · subst hr; simp [g, r₀]
        · simp [hr]
      rw [heq1, ← h1d g r₀ (i r₀).val, ← heq2, ih (Nat.le_of_succ_le hn)]
  have hfull := hpref d le_rfl
  have hz : (fun r : Fin d ↦ if r.1 < d then (0 : ZMod k) else i r) = 0 := by
    ext r; simp [r.2]
  rw [hz] at hfull
  exact hfull.symm

private lemma V_seen_sdiff_subset_V_cur_popQCurStep {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) :
    (popQCurStep σ st).V_seen \ st.V_seen ⊆ (popQCurStep σ st).V_cur := by
  cases hQ : st.Q_cur with
  | nil => simp [popQCurStep_def, hQ]
  | cons h' rest =>
    rw [popQCurStep_def, hQ]; dsimp only
    split_ifs
    · intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hx).1 with rfl | hmem
      · exact Finset.mem_insert_self _ _
      · exact ((Finset.mem_sdiff.mp hx).2 hmem).elim
    · simp

private lemma V_seen_sdiff_subset_V_cur_runGenSteps {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} (n : ℕ) (stop : StubState deg → Bool)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    (runGenSteps n stop σ st).V_seen \ st.V_seen ⊆ (runGenSteps n stop σ st).V_cur := by
  induction n generalizing st with
  | zero => simp
  | succ n ih =>
    rw [runGenSteps_succ]
    split_ifs with hs
    · exact ih st
    · intro x hx
      by_cases hx1 : x ∈ (popQCurStep σ st).V_seen
      · have hvc := V_seen_sdiff_subset_V_cur_popQCurStep σ st
          (Finset.mem_sdiff.mpr ⟨hx1, (Finset.mem_sdiff.mp hx).2⟩)
        exact (runGenSteps_bounds n stop σ (popQCurStep σ st)).2.2.1 hvc
      · exact ih (popQCurStep σ st) (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx1⟩)

private lemma V_seen_sdiff_subset_V_cur_growRounds {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} (K_seed G_grow : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    (growRounds K_seed G_grow σ st).V_seen \ st.V_seen ⊆ (growRounds K_seed G_grow σ st).V_cur := by
  have h1 : ∀ s : StubState deg,
      (growRound K_seed σ s).V_seen \ s.V_seen ⊆ (growRound K_seed σ s).V_cur := fun s ↦ by
    rw [growRound_def]; split_ifs
    · simp
    · simpa [StubState.promoteNext_def] using V_seen_sdiff_subset_V_cur_runGenSteps
        s.Q_cur.length (fun u ↦ decide (K_seed ≤ u.Q_next.length)) σ s
  have hvc_sub : ∀ s : StubState deg, s.V_cur ⊆ (growRound K_seed σ s).V_cur := fun s ↦ by
    rw [growRound_def]; split_ifs
    · exact Finset.Subset.rfl
    · simpa [StubState.promoteNext_def] using
        (runGenSteps_bounds s.Q_cur.length _ σ s).2.2.1
  induction G_grow generalizing st with
  | zero => simp
  | succ G ih =>
    rw [growRounds_succ]
    have hvc_iter : (growRound K_seed σ st).V_cur ⊆
        (growRounds K_seed G σ (growRound K_seed σ st)).V_cur := by
      clear ih
      induction G generalizing st with
      | zero => simp
      | succ G ihG =>
        rw [growRounds_succ]
        exact (hvc_sub (growRound K_seed σ st)).trans (ihG (growRound K_seed σ st))
    intro x hx
    by_cases hx1 : x ∈ (growRound K_seed σ st).V_seen
    · exact hvc_iter (h1 st (Finset.mem_sdiff.mpr ⟨hx1, (Finset.mem_sdiff.mp hx).2⟩))
    · exact ih (growRound K_seed σ st) (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx1⟩)

private lemma repeatExplore_V_seen_closed_or_comp {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (T₁ : ℕ) (i : CompartmentIdx d k) (r : ℕ)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {st : StubState deg} (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ)
    (hclosed : ∀ y ∈ st.V_seen, componentFinset σ y ⊆ st.V_seen) :
    let res := repeatExplore T₁ i r σ st
    (res.2 = none → ∀ y ∈ res.1.V_seen, componentFinset σ y ⊆ res.1.V_seen) ∧
    (∀ v₀, res.2 = some v₀ → ∃ V_fail : Finset (CompartmentVertex d k m),
      #(V_fail \ st.V_seen) ≤ r * (T₁ + 1) ∧
      (∀ y ∈ V_fail, componentFinset σ y ⊆ V_fail) ∧
      res.1.V_seen ⊆ V_fail ∪ componentFinset σ v₀) := by
  have hσ : Function.Involutive σ := (isAllowedPartialMatching_iff.mp hallow).1
  induction r generalizing st with
  | zero =>
    rw [repeatExplore_zero]
    exact ⟨fun _ ↦ hclosed, fun _ h ↦ by cases h⟩
  | succ r ih =>
    rw [repeatExplore_succ]
    cases hsel : nextUnseenPosDeg deg i st.V_seen with
    | none => exact ⟨fun _ ↦ hclosed, fun _ h ↦ by cases h⟩
    | some v =>
      dsimp only
      obtain ⟨_, hv_not, _⟩ := nextUnseenPosDeg_spec hsel
      let stop0 := fun s : StubState deg ↦ decide (s.totalQueue = 0)
      let st_a := st.nextAttempt v
      let st₁ := runSteps T₁ stop0 σ st_a
      have hinv_a : StubInv st_a := hinv.nextAttempt hv_not
      have hagr_a : AgreesOn st_a.A st_a.f σ := by
        simpa [st_a, StubState.nextAttempt_def] using hagr
      obtain ⟨hinv₁, hagr₁⟩ := StubInv.runSteps hσ T₁ stop0 hinv_a hagr_a
      have hcinv₁ : StubCompInv σ v st₁ :=
        (stubCompInv_nextAttempt hagr v).runSteps hallow T₁ stop0 hinv_a
      have hcl₁ : AttemptClosureInv σ st.V_seen st₁ :=
        (AttemptClosureInv.nextAttempt σ hv_not).runSteps hσ T₁ stop0 hinv_a hagr_a
      have hV_card₁ : #(st₁.V_seen \ st.V_seen) ≤ T₁ + 1 := by
        have hb₁ : #(st₁.V_seen \ st_a.V_seen) ≤ T₁ := (runSteps_bounds T₁ stop0 σ st_a).2.2.2.2.1
        have hsub : st₁.V_seen \ st.V_seen ⊆ insert v (st₁.V_seen \ st_a.V_seen) := fun x hx ↦ by
          simp only [st_a, StubState.nextAttempt_def, Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
          by_cases hxv : x = v <;> [exact .inl hxv; exact .inr ⟨hx.1, by simp [hxv, hx.2]⟩]
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
      split_ifs with hq0
      · have hclosed₁ : ∀ y ∈ st₁.V_seen, componentFinset σ y ⊆ st₁.V_seen := by
          intro y hy
          rcases Finset.mem_union.mp (hcl₁.V_seen_sub hy) with hy_cur | hy_old
          · have hcy : componentFinset σ y = componentFinset σ v :=
              componentFinset_eq_of_mem (hcinv₁.V_cur_sub_comp hy_cur)
            rw [hcy]
            rcases componentFinset_eq_or_hit_of_empty hσ hcinv₁ hcl₁ hq0 with hcomp | ⟨z, hz, hzv⟩
            · rw [← hcomp]; exact hinv₁.V_cur_sub
            · rw [← componentFinset_eq_of_mem hzv]
              exact (hclosed z hz).trans hcl₁.V_init_sub
          · exact (hclosed y hy_old).trans hcl₁.V_init_sub
        obtain ⟨hnone, hsome⟩ := ih hinv₁ hagr₁ hclosed₁
        refine ⟨hnone, fun v₀ hv₀ ↦ ?_⟩
        obtain ⟨V_fail, hVf_card, hVf_cl, hVf_sub⟩ := hsome v₀ hv₀
        refine ⟨V_fail, ?_, hVf_cl, hVf_sub⟩
        have htri := finset_sdiff_card_triangle st.V_seen st₁.V_seen V_fail
        nlinarith [htri, hVf_card, hV_card₁]
      · refine ⟨fun h ↦ by simp at h, fun v₀ hv₀ ↦ ?_⟩
        dsimp only at hv₀; cases hv₀
        refine ⟨st.V_seen, by simp, hclosed, fun y hy ↦ ?_⟩
        rcases Finset.mem_union.mp (hcl₁.V_seen_sub hy) with hy_cur | hy_old
        · exact Finset.mem_union_right _ (hcinv₁.V_cur_sub_comp hy_cur)
        · exact Finset.mem_union_left _ hy_old

theorem localSpreadExplore_V_seen_and_A_spec {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T₁ R_att K_seed G_grow T_2 L_cap K_probe : ℕ) (hL : 1 ≤ L_cap)
    (i c_target : CompartmentIdx d k)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hbal : IsMacroBalancedMatching deg θ σ)
    {v₀ : CompartmentVertex d k m}
    (hseed : (localSeedExplore T₁ R_att K_seed G_grow i σ (emptyStubState deg)).2 = some v₀)
    (hlen : 2 * K_probe * L_cap ≤
      (localSeedExplore T₁ R_att K_seed G_grow i σ (emptyStubState deg)).1.Q_cur.length) :
    let res := localSpreadExplore hk3 θ B_max ν_crit T₁ R_att K_seed G_grow T_2 L_cap K_probe
      i c_target σ (emptyStubState deg)
    #res.1.A ≤ 2 * R_att * T₁ + 2 * G_grow * K_seed + 2 * K_probe * L_cap ∧
      #res.2.2 ≤ K_probe ∧
      ∀ z ∈ res.1.V_seen,
        z ∈ componentFinset σ v₀ ∨ #(componentFinset σ z) ≤ R_att * (T₁ + 1) := by
  have hallow : IsAllowedPartialMatching σ :=
    (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1
  have hσ : Function.Involutive σ := (isAllowedPartialMatching_iff.mp hallow).1
  have hinv₀ : StubInv (emptyStubState deg) := stubInv_emptyStubState deg
  have hagr₀ : AgreesOn (emptyStubState deg).A (emptyStubState deg).f σ :=
    agreesOn_emptyStubState deg σ
  let rep := repeatExplore T₁ i R_att σ (emptyStubState deg)
  have hrep_spec := repeatExplore_spec T₁ i R_att hallow hinv₀ hagr₀
  have hrep2 : rep.2 = some v₀ := by
    rw [localSeedExplore_def] at hseed; dsimp only at hseed
    cases h : rep.2 with
    | none => rw [h] at hseed; simp at hseed
    | some u => rw [h] at hseed; simpa using hseed
  obtain ⟨_, hrep_some⟩ := repeatExplore_V_seen_closed_or_comp T₁ i R_att hallow hinv₀ hagr₀
    (by simp [emptyStubState_V_seen])
  obtain ⟨V_fail, hVf_card, hVf_cl, hVf_sub⟩ := hrep_some v₀ hrep2
  rw [emptyStubState_V_seen, Finset.sdiff_empty] at hVf_card
  obtain ⟨_, _, _, hcinv_rep⟩ := hrep_spec.2.2.2.2.2.2.2 v₀ hrep2
  let seed := localSeedExplore T₁ R_att K_seed G_grow i σ (emptyStubState deg)
  have hseed_eq : seed.1 = growRounds K_seed G_grow σ rep.1 := by
    have hfull : seed = (growRounds K_seed G_grow σ rep.1, some v₀) := by
      dsimp only [seed]; rw [localSeedExplore_def]; dsimp only
      change (match rep.2 with | none => _ | some v₀ => _) = _
      rw [hrep2]
    exact congrArg Prod.fst hfull
  have hgrow := growRounds_spec K_seed G_grow hσ hrep_spec.2.2.2.2.1 hrep_spec.2.2.2.2.2.2.1
  have hcinv_seed : StubCompInv σ v₀ seed.1 :=
    hseed_eq ▸ hcinv_rep.growRounds K_seed G_grow hallow hrep_spec.2.2.2.2.1
  have hinv_seed : StubInv seed.1 := hseed_eq ▸ hgrow.2.2.2.2.2.2.1
  let mp := runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target seed.1.Q_cur σ
    (pauseStubState seed.1, ∅) K_probe
  have hmp := runMultiProbes_spec hk3 θ B_max ν_crit T_2 L_cap hL c_target hbal
    hinv_seed hcinv_seed K_probe hlen
  have hres_eq : localSpreadExplore hk3 θ B_max ν_crit T₁ R_att K_seed G_grow T_2 L_cap K_probe
      i c_target σ (emptyStubState deg) = (mp.1, some v₀, mp.2 \ mp.1.A) := by
    rw [localSpreadExplore_def]; dsimp only; rw [hseed]
  rw [hres_eq]; dsimp only
  refine ⟨?_, (Finset.card_le_card Finset.sdiff_subset).trans hmp.card_W_le, fun z hz ↦ ?_⟩
  · have hA_rep : #rep.1.A ≤ 2 * R_att * T₁ := by
      have h1 := hrep_spec.2.2.1
      rwa [emptyStubState_A, Finset.sdiff_empty] at h1
    have hA_seed : #(seed.1.A \ rep.1.A) ≤ 2 * G_grow * K_seed := hseed_eq ▸ hgrow.2.2.2.1
    have hA_mp : #(mp.1.A \ seed.1.A) ≤ 2 * K_probe * L_cap := hmp.card_A_le
    have ht1 : #mp.1.A ≤ #(mp.1.A \ seed.1.A) + #seed.1.A := by
      simpa using finset_sdiff_card_triangle ∅ seed.1.A mp.1.A
    have ht2 : #seed.1.A ≤ #(seed.1.A \ rep.1.A) + #rep.1.A := by
      simpa using finset_sdiff_card_triangle ∅ rep.1.A seed.1.A
    omega
  · by_cases hz_seed : z ∈ seed.1.V_seen
    · by_cases hz_rep : z ∈ rep.1.V_seen
      · rcases Finset.mem_union.mp (hVf_sub hz_rep) with hz_f | hz_c
        · exact .inr ((Finset.card_le_card (hVf_cl z hz_f)).trans hVf_card)
        · exact .inl hz_c
      · have hz_cur : z ∈ seed.1.V_cur := hseed_eq ▸
          V_seen_sdiff_subset_V_cur_growRounds K_seed G_grow σ rep.1
            (Finset.mem_sdiff.mpr ⟨hseed_eq ▸ hz_seed, hz_rep⟩)
        exact .inl (hcinv_seed.V_cur_sub_comp hz_cur)
    · exact .inl (hmp.V_new_spec z (Finset.mem_sdiff.mpr ⟨hz, hz_seed⟩)).1

theorem pos_deg_of_two_le_card_componentFinset {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {x : CompartmentVertex d k m} (hcard : 2 ≤ #(componentFinset σ x)) :
    1 ≤ deg x := by
  obtain ⟨y, hy, hyx⟩ :=
    (Finset.one_lt_card_iff_nontrivial.mp (Nat.one_lt_two.trans_le hcard)).exists_ne x
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (mem_componentFinset.mp hy)
  cases p with
  | nil => exact (hyx rfl).elim
  | @cons _ u _ e hl _ =>
    obtain ⟨h₁, -, -, -, -, hx, -⟩ := (toCompartmentGraph_adj σ x u).mp ⟨e, hl⟩
    exact Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨hx ▸ h₁.2⟩).ne'

end DeterministicClosure

/-! ### 2. Vertex-Started Spread from a Prior State and Two-Scale Pair Merging -/

section PairMerge

/-- Run `T₁` Phase-1 steps, `G_grow` seed-growth rounds, and `K_probe` subtree probes toward
`x.1` starting from `(pauseStubState st₁).nextAttempt x`, returning `(st_end, status, W_unexp)`
with `status = 0` (Phase-1 exhaustion), `1` (seed-frontier shortfall), or `2` (probes run). -/
noncomputable def vertexSpreadFromState {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T₁ K_seed G_grow T_2 L_cap K_probe : ℕ) (x : CompartmentVertex d k m)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st₁ : StubState deg) :
    StubState deg × ℕ × Finset (SimpleGraph.HalfEdge deg) :=
  let stop0 := fun s : StubState deg ↦ decide (s.totalQueue = 0)
  let st_r := runSteps T₁ stop0 σ ((pauseStubState st₁).nextAttempt x)
  if st_r.totalQueue = 0 then (st_r, 0, ∅)
  else
    let st_s := growRounds K_seed G_grow σ st_r
    if st_s.Q_cur.length < K_seed then (st_s, 1, ∅)
    else
      let mp := runMultiProbes hk3 θ B_max ν_crit T_2 L_cap x.1 st_s.Q_cur σ
        (pauseStubState st_s, ∅) K_probe
      (mp.1, 2, mp.2 \ mp.1.A)

theorem vertexSpreadFromState_spec {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T₁ K_seed G_grow T_2 L_cap K_probe : ℕ) (hL : 1 ≤ L_cap) (h2KL : 2 * K_probe * L_cap ≤ K_seed)
    {x : CompartmentVertex d k m} {st₁ : StubState deg} (hinv₁ : StubInv st₁)
    (hx_not : x ∉ st₁.V_seen)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hbal : IsMacroBalancedMatching deg θ σ)
    (hagr₁ : AgreesOn st₁.A st₁.f σ) :
    let res := vertexSpreadFromState hk3 θ B_max ν_crit T₁ K_seed G_grow T_2 L_cap K_probe x σ st₁
    StubInv res.1 ∧ st₁.A ⊆ res.1.A ∧
      AgreesOn st₁.A st₁.f res.1.f ∧ AgreesOn res.1.A res.1.f σ ∧
      #(res.1.A \ st₁.A) ≤ 2 * T₁ + 2 * G_grow * K_seed + 2 * K_probe * L_cap ∧
      (∀ σ', IsMacroBalancedMatching deg θ σ' → AgreesOn res.1.A res.1.f σ' →
        vertexSpreadFromState hk3 θ B_max ν_crit T₁ K_seed G_grow T_2 L_cap K_probe x σ' st₁ =
          res) ∧
      (res.2.1 = 0 ∨ res.2.1 = 1 ∨ res.2.1 = 2) ∧
      ((∀ z ∈ st₁.V_seen, z ∉ componentFinset σ x) →
        res.2.1 = 0 → #(componentFinset σ x) ≤ T₁ + 1) ∧
      (res.2.1 = 2 → res.2.2 ⊆ unexposedComp res.1.A x.1 ∧
        ∀ u ∈ res.2.2, u.1 ∈ componentFinset σ x) := by
  intro res
  have hallow : IsAllowedPartialMatching σ :=
    (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1
  have hσ : Function.Involutive σ := (isAllowedPartialMatching_iff.mp hallow).1
  let stop0 := fun s : StubState deg ↦ decide (s.totalQueue = 0)
  let st_p := pauseStubState st₁
  let st_a := st_p.nextAttempt x
  let st_r := runSteps T₁ stop0 σ st_a
  have hst_a_A : st_a.A = st₁.A := by simp [st_a, st_p, StubState.nextAttempt_def]
  have hst_a_f : st_a.f = st₁.f := by simp [st_a, st_p, StubState.nextAttempt_def]
  have hinv_p : StubInv st_p := stubInv_pauseStubState hinv₁
  have hx_not_p : x ∉ st_p.V_seen := by simpa [st_p, pauseStubState_V_seen] using hx_not
  have hinv_a : StubInv st_a := hinv_p.nextAttempt hx_not_p
  have hagr_a : AgreesOn st_a.A st_a.f σ := by rwa [hst_a_A, hst_a_f]
  obtain ⟨hinv_r, hagr_r⟩ := StubInv.runSteps hσ T₁ stop0 hinv_a hagr_a
  have hcinv_r : StubCompInv σ x st_r :=
    (stubCompInv_nextAttempt (by simpa [st_p] using hagr₁) x).runSteps hallow T₁ stop0 hinv_a
  have hcl_r : AttemptClosureInv σ st_p.V_seen st_r :=
    (AttemptClosureInv.nextAttempt σ hx_not_p).runSteps hσ T₁ stop0 hinv_a hagr_a
  have hb_r := runSteps_bounds T₁ stop0 σ st_a
  have hA_sub_r : st₁.A ⊆ st_r.A := hst_a_A ▸ hb_r.1
  have hA_old_r : AgreesOn st₁.A st₁.f st_r.f :=
    hst_a_A ▸ hst_a_f ▸ agreesOn_runSteps_of_agreesOn hσ T₁ stop0 hinv_a hagr_a
  have hAc_r : #(st_r.A \ st₁.A) ≤ 2 * T₁ := hst_a_A ▸ hb_r.2.2.2.1
  dsimp only [res, vertexSpreadFromState]
  split_ifs with hq0 hqs
  · refine ⟨hinv_r, hA_sub_r, hA_old_r, hagr_r, hAc_r.trans (by omega), fun σ' _ ha' ↦ ?_,
      .inl rfl, fun hdisj _ ↦ ?_, fun h ↦ by simp at h⟩
    · have hcon : runSteps T₁ stop0 σ' st_a = st_r := runSteps_congr_of_agreesOn T₁ stop0 hagr_r ha'
      rw [hcon, ite_eq_left hq0]
    · rcases componentFinset_eq_or_hit_of_empty hσ hcinv_r hcl_r hq0 with hcomp | ⟨z, hz, hzx⟩
      · rw [← hcomp]
        have hb_vc : #(st_r.V_cur \ st_a.V_cur) ≤ T₁ := hb_r.2.2.2.2.2.1
        have hc0 : #st_a.V_cur = 1 := by simp [st_a, StubState.nextAttempt_def]
        have hin : #st_r.V_cur ≤ #st_a.V_cur + #(st_r.V_cur \ st_a.V_cur) :=
          (Finset.card_le_card fun z hz ↦ by
            by_cases h : z ∈ st_a.V_cur <;> simp [h, hz]).trans (Finset.card_union_le _ _)
        omega
      · exact (hdisj z (by simpa [st_p, pauseStubState_V_seen] using hz) hzx).elim
  · let st_s := growRounds K_seed G_grow σ st_r
    obtain ⟨hAs_g, _, _, hAc_g, _, _, hinv_s, haold_g, hagr_s, -⟩ :=
      growRounds_spec K_seed G_grow hσ hinv_r hagr_r
    change #(st_s.A \ st_r.A) ≤ 2 * G_grow * K_seed at hAc_g
    have hAc_s : #(st_s.A \ st₁.A) ≤ 2 * T₁ + 2 * G_grow * K_seed := by
      have ht := finset_sdiff_card_triangle st₁.A st_r.A st_s.A; omega
    refine ⟨hinv_s, hA_sub_r.trans hAs_g, agreesOn_iff.mpr fun z hz ↦
      (agreesOn_iff.mp haold_g z (hA_sub_r hz)).trans (agreesOn_iff.mp hA_old_r z hz),
      hagr_s, hAc_s.trans (by omega), fun σ' _ ha' ↦ ?_, .inr (.inl rfl),
      fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    have ha_r' : AgreesOn st_r.A st_r.f σ' := agreesOn_iff.mpr fun z hz ↦
      (agreesOn_iff.mp ha' z (hAs_g hz)).trans (agreesOn_iff.mp haold_g z hz)
    have hcon_r : runSteps T₁ stop0 σ' st_a = st_r :=
      runSteps_congr_of_agreesOn T₁ stop0 hagr_r ha_r'
    have hcon_s : growRounds K_seed G_grow σ' st_r = st_s :=
      growRounds_congr_of_agreesOn K_seed G_grow hσ hinv_r hagr_r ha'
    rw [hcon_r, ite_eq_right hq0, hcon_s, ite_eq_left hqs]
  · let st_s := growRounds K_seed G_grow σ st_r
    have hK_ge : K_seed ≤ st_s.Q_cur.length := not_lt.mp hqs
    obtain ⟨hAs_g, _, _, hAc_g, _, _, hinv_s, haold_g, hagr_s, -⟩ :=
      growRounds_spec K_seed G_grow hσ hinv_r hagr_r
    change #(st_s.A \ st_r.A) ≤ 2 * G_grow * K_seed at hAc_g
    have hcinv_s : StubCompInv σ x st_s := hcinv_r.growRounds K_seed G_grow hallow hinv_r
    let mp := runMultiProbes hk3 θ B_max ν_crit T_2 L_cap x.1 st_s.Q_cur σ
      (pauseStubState st_s, ∅) K_probe
    have hmp := runMultiProbes_spec hk3 θ B_max ν_crit T_2 L_cap hL x.1 hbal
      hinv_s hcinv_s K_probe (h2KL.trans hK_ge)
    have hinv_ps : StubInv (pauseStubState st_s) := stubInv_pauseStubState hinv_s
    have hagr_ps : AgreesOn (pauseStubState st_s).A (pauseStubState st_s).f σ := by
      simpa using hagr_s
    have hAc_tot : #(mp.1.A \ st₁.A) ≤ 2 * T₁ + 2 * G_grow * K_seed + 2 * K_probe * L_cap := by
      have ht1 := finset_sdiff_card_triangle st₁.A st_s.A mp.1.A
      have ht2 := finset_sdiff_card_triangle st₁.A st_r.A st_s.A
      have hmpA : #(mp.1.A \ st_s.A) ≤ 2 * K_probe * L_cap := hmp.card_A_le
      omega
    refine ⟨hmp.inv, hA_sub_r.trans (hAs_g.trans hmp.A_sub),
      agreesOn_iff.mpr fun z hz ↦ (agreesOn_iff.mp hmp.agrees_old z (hAs_g (hA_sub_r hz))).trans
        ((agreesOn_iff.mp haold_g z (hA_sub_r hz)).trans (agreesOn_iff.mp hA_old_r z hz)),
      hmp.agrees, hAc_tot, fun σ' _ ha' ↦ ?_, .inr (.inr rfl),
      fun _ h ↦ by simp at h, fun _ ↦ ⟨fun u hu ↦ mem_unexposedComp.mpr
        ⟨(hmp.W_spec u (Finset.sdiff_subset hu)).1, (Finset.mem_sdiff.mp hu).2⟩,
        fun u hu ↦ (hmp.W_spec u (Finset.sdiff_subset hu)).2.2.1⟩⟩
    have ha_s' : AgreesOn st_s.A st_s.f σ' := agreesOn_iff.mpr fun z hz ↦
      (agreesOn_iff.mp ha' z (hmp.A_sub hz)).trans (agreesOn_iff.mp hmp.agrees_old z hz)
    have ha_r' : AgreesOn st_r.A st_r.f σ' := agreesOn_iff.mpr fun z hz ↦
      (agreesOn_iff.mp ha_s' z (hAs_g hz)).trans (agreesOn_iff.mp haold_g z hz)
    have hcon_r : runSteps T₁ stop0 σ' st_a = st_r :=
      runSteps_congr_of_agreesOn T₁ stop0 hagr_r ha_r'
    have hcon_s : growRounds K_seed G_grow σ' st_r = st_s :=
      growRounds_congr_of_agreesOn K_seed G_grow hσ hinv_r hagr_r ha_s'
    have hcon_mp : runMultiProbes hk3 θ B_max ν_crit T_2 L_cap x.1 st_s.Q_cur σ'
        (pauseStubState st_s, ∅) K_probe = mp :=
      runMultiProbes_congr_of_agreesOn hk3 θ B_max ν_crit T_2 L_cap x.1 st_s.Q_cur hbal
        (ms₀ := (pauseStubState st_s, ∅)) hinv_ps hagr_ps K_probe ha'
    rw [hcon_r, ite_eq_right hq0, hcon_s, ite_eq_right hqs, hcon_mp]

theorem log_pow_div_rpow_tendsto_zero_gc (p : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ p / x ^ α) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 p one_ne_zero).comp
    (tendsto_rpow_atTop hα)
  simp only [one_mul, add_zero] at h1
  refine Tendsto.congr' ?_ ((h1.const_mul (α ^ p)⁻¹).trans (by simp))
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  dsimp only [Function.comp_def]
  rw [Real.log_rpow (zero_lt_one.trans hx), mul_pow]
  field_simp [pow_ne_zero p hα.ne']

theorem exists_vertexSpreadFromState_fiber {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    (hconv : ConvergentDegreeSeq k m deg D) (hμD_pos : 0 < ∫ r : ℕ, (r : ℝ) ∂D)
    (ν_sub : Measure ℕ) [IsProbabilityMeasure ν_sub] {B_max : ℕ} (hB2 : 2 ≤ B_max)
    (hνB : ν_sub (Set.Ioi B_max) = 0) (hsup : 1 < offspringMean ν_sub)
    {θ δ_exp ε_A ε_coll q_root s_step ρ_step : ℝ}
    (hεc : ε_coll ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hq : q_root ∈ Set.Ioo (0 : ℝ) 1) (hs : s_step ∈ Set.Ioo q_root 1)
    (hρ : ρ_step ∈ Set.Ioo (0 : ℝ) 1)
    (hdrift : 0 < (1 - ε_coll) * (offspringMean ν_sub - 1) - 3 * ε_coll)
    (hm_top : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop)
    (hprop_full : ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 ≤ k n ∧ 1 ≤ m n ∧
      (∀ c S, S ⊆ compartmentFinset d (k n) (m n) c → (#S : ℝ) ≤ δ_exp * (m n : ℝ) →
        ∑ x ∈ S, (deg n x : ℝ) ≤ ε_A * (m n : ℝ)) ∧
      ∀ (i : CompartmentIdx d (k n)) (A : Finset (SimpleGraph.HalfEdge (deg n)))
        (f : SimpleGraph.HalfEdge (deg n) → SimpleGraph.HalfEdge (deg n))
        (V_seen : Finset (CompartmentVertex d (k n) (m n))) (h' : SimpleGraph.HalfEdge (deg n)),
        (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m n : ℝ)) →
        (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m n : ℝ)) →
        h' ∈ unexposedComp A i →
        (∀ r : ℕ, ∀ j ∈ ProbabilityTheory.torusBall i 1,
          (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) * (compartmentModelMeasure (deg n)).real
              {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} ≤
            (compartmentModelMeasure (deg n)).real
              ({σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} ∩
                {σ | σ h' ≠ h' ∧ (σ h').1 ∉ V_seen ∧ (σ h').1.1 = j ∧
                  r < stepOffspring (deg n) σ A V_seen B_max h'})) ∧
        (∀ {g : ℕ → ℝ}, Antitone g →
          ∫ σ in {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ},
            g (stepOffspring (deg n) σ A V_seen B_max h') ∂(compartmentModelMeasure (deg n)) ≤
            (∫ j : ℕ, g j ∂ν_sub) * (compartmentModelMeasure (deg n)).real
              {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ}) ∧
        (compartmentModelMeasure (deg n)).real
            ({σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} ∩
              {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
          ε_coll * (compartmentModelMeasure (deg n)).real
            {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} ∧
        (∀ t_base ∈ ({q_root, s_step} : Set ℝ),
          ∫ σ in {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ},
            t_base ^ stepDelta (deg n) σ A V_seen B_max h' ∂(compartmentModelMeasure (deg n)) ≤
            (if t_base = q_root then 1 else ρ_step) * (compartmentModelMeasure (deg n)).real
              {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ}) ∧
        (∀ S : Finset (SimpleGraph.HalfEdge (deg n)),
          (compartmentModelMeasure (deg n)).real
              ({σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} ∩ {σ | σ h' ∈ S}) ≤
            (8 * ((#S : ℝ) + 1) / ((∫ r : ℕ, (r : ℝ) ∂D) * (m n : ℝ))) *
              (compartmentModelMeasure (deg n)).real
                {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ}))
    (τ K_exp : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 2 / 3) (hK : 0 < K_exp) :
    ∃ β_step₂ > 0, ∃ c_grow₂ > 0, ∃ C_dist₂ > 0, ∃ N_v : ℕ,
      ∀ (n : ℕ) (_hn : N_v ≤ n) (hk3 : 3 ≤ k n),
        let T₁ := max 1 (Nat.ceil (β_step₂ * Real.log (m n : ℝ)))
        let G_grow := max 1 (Nat.ceil (c_grow₂ * Real.log (m n : ℝ)))
        let K_seed := 2 * max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 8)))
        let T_2 := max 1 (Nat.ceil ((C_dist₂ * Real.log (m n : ℝ)) ^ 2))
        let L_cap := max 1 (Nat.ceil ((m n : ℝ) ^ (τ / 8)))
        let K_probe := max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3 - 3 * τ / 8)))
        let M_unexp := max 1 (Nat.ceil ((1 / 2 : ℝ) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)))
        let ν_crit := criticalThinnedLaw ν_sub
        2 * K_probe * L_cap ≤ K_seed ∧
        ∀ (x : CompartmentVertex d (k n) (m n)) (st₁ : StubState (deg n)),
          StubInv st₁ → x ∉ st₁.V_seen → 1 ≤ deg n x →
          (∀ c, (#(st₁.V_seen.filter (·.1 = c)) : ℝ) + 1 + (T₁ : ℝ) +
            ((G_grow * K_seed : ℕ) : ℝ) + ((K_probe * L_cap : ℕ) : ℝ) ≤ δ_exp * (m n : ℝ)) →
          let μ := compartmentModelMeasure (deg n)
          let E₁ := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st₁.A st₁.f σ}
          let res := fun σ ↦ vertexSpreadFromState hk3 θ B_max ν_crit T₁ K_seed G_grow
            T_2 L_cap K_probe x σ st₁
          μ.real (E₁ ∩ {σ | (res σ).2.1 = 1 ∨ ((res σ).2.1 = 2 ∧ #(res σ).2.2 < M_unexp)}) ≤
            (1 / 2 : ℝ) * (m n : ℝ) ^ (-K_exp) * μ.real E₁ := by
  obtain ⟨N₀, hprop⟩ := hprop_full
  obtain ⟨η', hη1, hη32, θ_g, hθg, hmgf_le⟩ :=
    exist_growth_rate_params_three ν_sub hνB hεc.1.le (hεc.2.trans (by norm_num)) hdrift
  let η'' : ℝ := (1 + η') / 2
  have hη''1 : 1 < η'' := by dsimp [η'']; linarith
  have hη''_lt : η'' < η' := by dsimp [η'']; linarith
  let c_q : ℝ := 2 * (K_exp + 3) / (θ_g * (η' - η''))
  have hc_q : 0 < c_q := div_pos (by linarith) (mul_pos hθg (sub_pos.mpr hη''_lt))
  have hs0 : 0 < s_step := hq.1.trans hs.1
  have hlogs_neg : Real.log s_step < 0 := Real.log_neg hs0 hs.2
  have hlogρ_neg : Real.log ρ_step < 0 := Real.log_neg hρ.1 hρ.2
  let β_step₂ : ℝ := (K_exp + 3 + c_q * (-Real.log s_step)) / (-Real.log ρ_step)
  have hβ₂ : 0 < β_step₂ := div_pos (by linarith [mul_pos hc_q (neg_pos.mpr hlogs_neg)])
    (neg_pos.mpr hlogρ_neg)
  let c_grow₂ : ℝ := 2 / Real.log η''
  have hc_grow₂ : 0 < c_grow₂ := div_pos zero_lt_two (Real.log_pos hη''1)
  let C_dist₂ : ℝ := 2 * (β_step₂ + 1) + 2 * (c_grow₂ + 1) + 4
  have hC_dist₂ : 0 < C_dist₂ := by dsimp [C_dist₂]; positivity
  obtain ⟨N_sp, hsp⟩ := exists_seed_to_spread_fiber hd hconv hμD_pos ν_sub hB2 hνB hsup hm_top
    ⟨N₀, fun n hn ↦ let h := hprop n hn; ⟨h.1, h.2.1, h.2.2.1, fun i A f V h' hf hA hV hh' ↦
      ⟨(h.2.2.2 i A f V h' hf hA hV hh').1, (h.2.2.2 i A f V h' hf hA hV hh').2.2.2.2⟩⟩⟩
    τ C_dist₂ hτ0 hτ1 hC_dist₂
  have hev_asymp : ∀ᶠ n : ℕ in atTop,
      let xm := (m n : ℝ)
      let T₁ := max 1 (Nat.ceil (β_step₂ * Real.log xm))
      let G_grow := max 1 (Nat.ceil (c_grow₂ * Real.log xm))
      let T_2 := max 1 (Nat.ceil ((C_dist₂ * Real.log xm) ^ 2))
      max 8 (1 / s_step) ≤ xm ∧
      4 + 2 * xm ≤ (1 / (2 * η'')) * xm ^ 2 ∧
      1 + c_grow₂ * Real.log xm ≤ xm ∧
      ((T₁ + G_grow + 1 : ℕ) : ℝ) ≤ Real.sqrt (T_2 : ℝ) ∧
      2 * Real.exp (-(Real.log 2 / 8) * xm ^ ((2 : ℝ) / 3 - τ / 2)) ≤
        (1 / 4 : ℝ) * xm ^ (-K_exp) := by
    let γ : ℝ := (2 : ℝ) / 3 - τ / 2
    have hγ : 0 < γ := by dsimp [γ]; linarith
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [pow_one, Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlog_exp := (log_pow_div_rpow_tendsto_zero_gc 1 hγ).comp hm_top
    filter_upwards [hm_top.eventually_ge_atTop
        (max (Real.exp 3) (max (16 * η'') (max 8 (1 / s_step)))),
      (hlog_div.comp hm_top).eventually (gt_mem_nhds (inv_pos.mpr (by linarith : 0 < 2 * c_grow₂))),
      hlog_exp.eventually (gt_mem_nhds (div_pos (by positivity : 0 < Real.log 2 / 8)
        (by positivity : 0 < K_exp + 3)))] with n hm_big hlog_s hle
    intro xm T₁ G_grow T_2
    have hm_e3 : Real.exp 3 ≤ xm := (le_max_left _ _).trans hm_big
    have hm_16η : 16 * η'' ≤ xm :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hm_big)
    have hm_8s : max 8 (1 / s_step) ≤ xm :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hm_big)
    have hx8 : (8 : ℝ) ≤ xm := (le_max_left _ _).trans hm_8s
    have hx_pos : 0 < xm := by linarith only [hx8]
    have hlog_ge3 : (3 : ℝ) ≤ Real.log xm := by
      rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hm_e3
    refine ⟨hm_8s, ?_, ?_, ?_, ?_⟩
    · have h1 : 4 * (2 * η'') + 2 * (2 * η'') * xm ≤ xm * xm := by
        nlinarith [hx8, hη''1, hm_16η]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 2 * η'')]
      linarith [show 2 * xm ^ 2 / 2 = xm * xm by ring]
    · dsimp only [Function.comp_def] at hlog_s
      have h1 := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hx_pos).mp hlog_s).le hc_grow₂.le
      have h2 : c_grow₂ * ((2 * c_grow₂)⁻¹ * xm) = xm / 2 := by field_simp [hc_grow₂.ne']
      linarith
    · have hT1_ub : (T₁ : ℝ) ≤ 2 * (β_step₂ + 1) * Real.log xm := by
        dsimp only [T₁]; push_cast
        refine max_le (by nlinarith only [hβ₂, hlog_ge3]) ?_
        have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ β_step₂ * Real.log xm)).le
        nlinarith only [h1, hβ₂, hlog_ge3]
      have hG_ub : (G_grow : ℝ) ≤ 2 * (c_grow₂ + 1) * Real.log xm := by
        dsimp only [G_grow]; push_cast
        refine max_le (by nlinarith only [hc_grow₂, hlog_ge3]) ?_
        have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ c_grow₂ * Real.log xm)).le
        nlinarith only [h1, hc_grow₂, hlog_ge3]
      have hsqrt_ge : C_dist₂ * Real.log xm ≤ Real.sqrt (T_2 : ℝ) := by
        have h1 : (C_dist₂ * Real.log xm) ^ 2 ≤ (T_2 : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
        exact (Real.sqrt_sq (by dsimp [C_dist₂]; positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)
      refine le_trans ?_ hsqrt_ge
      push_cast; dsimp only [C_dist₂]; linarith only [hT1_ub, hG_ub, hlog_ge3]
    · dsimp only [Function.comp_def] at hle
      rw [pow_one] at hle
      have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hx_pos γ)).mp hle
      rw [div_mul_eq_mul_div] at h1
      have h2 := (lt_div_iff₀ (by positivity : 0 < K_exp + 3)).mp h1
      have h8_exp : (8 : ℝ) ≤ Real.exp (3 * Real.log xm) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log hx_pos]
        have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        rw [this]; exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      have hlog8 : Real.log 8 ≤ 3 * Real.log xm :=
        (Real.log_le_iff_le_exp (by norm_num)).mpr h8_exp
      have hexp_le : -(Real.log 2 / 8) * xm ^ γ ≤ -K_exp * Real.log xm - Real.log 8 := by
        nlinarith only [h2, hlog8, hlog_ge3]
      calc 2 * Real.exp (-(Real.log 2 / 8) * xm ^ γ)
          ≤ 2 * Real.exp (-K_exp * Real.log xm - Real.log 8) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
        _ = (1 / 4 : ℝ) * xm ^ (-K_exp) := by
            rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 8),
              mul_comm (-K_exp), ← Real.rpow_def_of_pos hx_pos]
            ring
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp hev_asymp
  refine ⟨β_step₂, hβ₂, c_grow₂, hc_grow₂, C_dist₂, hC_dist₂, max N₀ (max N_sp N_ev),
    fun n hn hk3 ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_sp : N_sp ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_ev : N_ev ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨_, _, hdeg_sub, hloc_full⟩ := hprop n hn0
  obtain ⟨h2KL, hsp_n⟩ := hsp n hn_sp hk3
  obtain ⟨hm_8s, hquad_n, hcg_le, hdist_n, hexp_n⟩ := hN_ev n hn_ev
  intro T₁ G_grow K_seed T_2 L_cap K_probe M_unexp ν_crit
  refine ⟨h2KL, fun x st₁ hinv₁ hx_not hdeg_x hV_bud ↦ ?_⟩
  intro μ E₁ res
  let xm := (m n : ℝ)
  change max 8 (1 / s_step) ≤ xm at hm_8s
  change 4 + 2 * xm ≤ (1 / (2 * η'')) * xm ^ 2 at hquad_n
  change 1 + c_grow₂ * Real.log xm ≤ xm at hcg_le
  change ((T₁ + G_grow + 1 : ℕ) : ℝ) ≤ Real.sqrt (T_2 : ℝ) at hdist_n
  change 2 * Real.exp (-(Real.log 2 / 8) * xm ^ ((2 : ℝ) / 3 - τ / 2)) ≤
    (1 / 4 : ℝ) * xm ^ (-K_exp) at hexp_n
  have hx8 : (8 : ℝ) ≤ xm := (le_max_left _ _).trans hm_8s
  have hm_pos : 0 < xm := by linarith only [hx8]
  have hm_ge1 : (1 : ℝ) ≤ xm := by linarith only [hx8]
  have hs_inv_le : s_step⁻¹ ≤ xm :=
    ((le_max_right (8 : ℝ) (1 / s_step)).trans hm_8s).trans' (by simp [one_div])
  let q_thresh := max 1 (Nat.ceil (c_q * Real.log xm))
  let stop0 := fun s : StubState (deg n) ↦ decide (s.totalQueue = 0)
  let st_a := (pauseStubState st₁).nextAttempt x
  let st_r := fun σ ↦ runSteps T₁ stop0 σ st_a
  let st_s := fun σ ↦ growRounds K_seed G_grow σ (st_r σ)
  have hx_not_p : x ∉ (pauseStubState st₁).V_seen := by simpa using hx_not
  have hinv_a : StubInv st_a := (stubInv_pauseStubState hinv₁).nextAttempt hx_not_p
  have hEa_eq : {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st_a.A st_a.f σ} = E₁ := by
    ext σ; simp [st_a, E₁, StubState.nextAttempt_def]
  have hb1 : μ.real (E₁ ∩ {σ | 0 < (st_r σ).totalQueue ∧ (st_r σ).totalQueue < q_thresh}) ≤
      xm ^ (-(K_exp + 2)) * μ.real E₁ := by
    let step := fun σ s ↦ if stop0 s then s else stubStep σ s
    let W_s := fun s : StubState (deg n) ↦
      if s.totalQueue = 0 then (0 : ℝ) else s_step ^ (s.totalQueue : ℤ)
    let P_inv (j : ℕ) (st : StubState (deg n)) : Prop :=
      StubInv st ∧ st_a.V_seen ⊆ st.V_seen ∧ #(st.V_seen \ st_a.V_seen) ≤ j
    have hP_step : ∀ j < T₁, ∀ σ st, P_inv j st → IsMacroBalancedMatching (deg n) θ σ →
        AgreesOn st.A st.f σ → P_inv (j + 1) (step σ st) := fun j _ σ st ⟨hi, hsub, hc⟩ hb ha ↦ by
      have hσ_inv := (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
        (isMacroBalancedMatching_iff.mp hb).1).1).1
      dsimp only [step]; split_ifs
      · exact ⟨hi, hsub, hc.trans (Nat.le_succ _)⟩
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
        have htri := finset_sdiff_card_triangle st_a.V_seen st.V_seen (stubStep σ st).V_seen
        exact ⟨hi.stubStep hσ_inv ha, hsub.trans hsr, by omega⟩
    have hA_step : ∀ j < T₁, ∀ σ st, P_inv j st → IsMacroBalancedMatching (deg n) θ σ →
        AgreesOn st.A st.f σ → st.A ⊆ (step σ st).A ∧ AgreesOn st.A st.f (step σ st).f ∧
        AgreesOn (step σ st).A (step σ st).f σ ∧
        (∀ σ', IsMacroBalancedMatching (deg n) θ σ' →
          AgreesOn (step σ st).A (step σ st).f σ' → step σ' st = step σ st) :=
      fun _ _ σ st ⟨hi, _, _⟩ hb ha ↦ stubStep_agrees_bundle stop0
        ((isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
          (isMacroBalancedMatching_iff.mp hb).1).1).1) hi ha
    have hV_j : ∀ j < T₁, ∀ st, P_inv j st →
        ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * xm := fun _ _ st ⟨_, _, hc⟩ c ↦ by
      have hsub : st.V_seen.filter (·.1 = c) ⊆
          insert x (st₁.V_seen.filter (·.1 = c)) ∪ (st.V_seen \ st_a.V_seen) := fun z hz ↦ by
        obtain ⟨hzV, hzc⟩ := Finset.mem_filter.mp hz
        by_cases hza : z ∈ st_a.V_seen
        · simp only [st_a, StubState.nextAttempt_def, pauseStubState_V_seen,
            Finset.mem_insert] at hza
          rcases hza with rfl | hz1
          · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
          · exact Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz1, hzc⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzV, hza⟩)
      have hle_nat : #(st.V_seen.filter (·.1 = c)) ≤ #(st₁.V_seen.filter (·.1 = c)) + 1 + T₁ := by
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_insert_le x (st₁.V_seen.filter (·.1 = c))
        omega
      have hb := hV_bud c
      have hnn1 : (0 : ℝ) ≤ ((G_grow * K_seed : ℕ) : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ ((K_probe * L_cap : ℕ) : ℝ) := Nat.cast_nonneg _
      have hcast : (#(st.V_seen.filter (·.1 = c)) : ℝ) ≤
          (#(st₁.V_seen.filter (·.1 = c)) : ℝ) + 1 + (T₁ : ℝ) := by exact_mod_cast hle_nat
      linarith
    rw [← hEa_eq]
    have hint : ∫ σ in {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st_a.A st_a.f σ},
        W_s (st_r σ) ∂μ ≤ ρ_step ^ T₁ * W_s st_a *
        μ.real {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st_a.A st_a.f σ} := by
      simpa [μ, step, st_r, runSteps_def] using balSet_supermartingale_steps hρ.1.le T₁ step
        (fun _ s ↦ W_s s) P_inv hP_step hA_step (fun j hj st hP _ ↦
          (phase_step_integrals hq hs hεc hdeg_sub
            (fun i A f V h' hf hA hV hh' ↦
              ⟨(hloc_full i A f V h' hf hA hV hh').2.2.1,
                (hloc_full i A f V h' hf hA hV hh').2.2.2.1⟩)
            hP.1 (hV_j j hj st hP)).1)
        T₁ 0 (zero_add T₁).le st_a ⟨hinv_a, Finset.Subset.rfl, by simp⟩
    have hq_a : 1 ≤ st_a.totalQueue := by
      simpa [st_a, StubState.nextAttempt_totalQueue] using hdeg_x
    have hWs_le1 : W_s st_a ≤ 1 := by
      dsimp only [W_s]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zpow_natCast]
      exact pow_le_one₀ hs0.le hs.2.le
    have hmark := integral_balSet_le_of_nonneg_weight (deg := deg n)
      (E := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st_a.A st_a.f σ})
      {σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n)) |
        0 < (st_r σ).totalQueue ∧ (st_r σ).totalQueue < q_thresh}
      (pow_pos hs0 q_thresh) (W := fun σ ↦ W_s (st_r σ))
      (fun σ _ ↦ by dsimp only [W_s]; split_ifs <;> [exact le_rfl; exact zpow_nonneg hs0.le _])
      fun σ hσ ↦ by
        dsimp only [W_s]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ.2.1.ne', zpow_natCast]
        exact pow_le_pow_of_le_one hs0.le hs.2.le hσ.2.2.le
    refine hmark.trans ((div_le_div_of_nonneg_right
      (hint.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWs_le1
        (pow_nonneg hρ.1.le _)) measureReal_nonneg)) (pow_pos hs0 q_thresh).le).trans ?_)
    have hlogm_nn : 0 ≤ Real.log xm := Real.log_nonneg hm_ge1
    have hq_le : (q_thresh : ℝ) ≤ 1 + c_q * Real.log xm := by
      dsimp [q_thresh]; push_cast
      have hceil := Nat.ceil_lt_add_one (mul_nonneg hc_q.le hlogm_nn)
      exact max_le (by linarith [mul_nonneg hc_q.le hlogm_nn]) (by linarith)
    have hT1_ge : β_step₂ * Real.log xm ≤ (T₁ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hpow_le : ρ_step ^ T₁ / s_step ^ q_thresh ≤ xm ^ (-(K_exp + 2)) := by
      have hs_den : s_step ^ (1 + c_q * Real.log xm) ≤ s_step ^ (q_thresh : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hs0 hs.2.le hq_le
      rw [← Real.rpow_natCast s_step, ← Real.rpow_natCast ρ_step]
      have hnum : ρ_step ^ (T₁ : ℝ) ≤ ρ_step ^ (β_step₂ * Real.log xm) :=
        Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2.le hT1_ge
      calc ρ_step ^ (T₁ : ℝ) / s_step ^ (q_thresh : ℝ)
          ≤ ρ_step ^ (β_step₂ * Real.log xm) / s_step ^ (1 + c_q * Real.log xm) :=
            div_le_div₀ (Real.rpow_nonneg hρ.1.le _) hnum (Real.rpow_pos_of_pos hs0 _) hs_den
        _ = s_step⁻¹ * xm ^ (-(K_exp + 3)) := by
            rw [Real.rpow_add hs0, Real.rpow_one, mul_comm s_step, ← div_div,
              div_eq_mul_inv _ s_step, mul_comm _ (s_step⁻¹),
              Real.rpow_def_of_pos hρ.1, Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos hm_pos,
              ← Real.exp_sub]
            congr 2
            have hlogρ_ne : Real.log ρ_step ≠ 0 := hlogρ_neg.ne
            have hneg_logρ_ne : -Real.log ρ_step ≠ 0 := neg_ne_zero.mpr hlogρ_ne
            dsimp [β_step₂]; field_simp [hlogρ_ne, hneg_logρ_ne]; ring
        _ ≤ xm * xm ^ (-(K_exp + 3)) :=
            mul_le_mul_of_nonneg_right hs_inv_le (Real.rpow_nonneg hm_pos.le _)
        _ = xm ^ (-(K_exp + 2)) := by
            nth_rw 1 [← Real.rpow_one xm]; rw [← Real.rpow_add hm_pos]; congr 1; ring
    rw [mul_one, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hpow_le measureReal_nonneg
  have hσ_of_bal : ∀ σ, IsMacroBalancedMatching (deg n) θ σ → Function.Involutive σ := fun σ hb ↦
    (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
      (isMacroBalancedMatching_iff.mp hb).1).1).1
  have hb2 : μ.real (E₁ ∩ {σ | q_thresh ≤ (st_r σ).totalQueue ∧
        (st_s σ).Q_cur.length < K_seed}) ≤ xm ^ (-(K_exp + 2)) * μ.real E₁ := by
    let S₂ := {σ | q_thresh ≤ (st_r σ).totalQueue ∧ (st_s σ).Q_cur.length < K_seed}
    obtain ⟨I_r, hI_r, hdisj_r, hunion_r⟩ := balSet_fiber_partition (deg := deg n) (θ := θ)
      (A₀ := st_a.A) (f₀ := st_a.f) st_r
      (fun σ _ _ ↦ (runSteps_bounds T₁ stop0 σ st_a).1)
      (fun σ hb ha ↦ agreesOn_runSteps_of_agreesOn (hσ_of_bal σ hb) T₁ stop0 hinv_a ha)
      (fun σ hb ha ↦ (StubInv.runSteps (hσ_of_bal σ hb) T₁ stop0 hinv_a ha).2)
      (fun σ hb ha σ' _ ha' ↦ runSteps_congr_of_agreesOn T₁ stop0
        (StubInv.runSteps (hσ_of_bal σ hb) T₁ stop0 hinv_a ha).2 ha')
    rw [hEa_eq] at hunion_r
    let E' (s : StubState (deg n)) := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn s.A s.f σ}
    have hdecomp (T : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n)))) :
        μ.real (E₁ ∩ T) = ∑ s ∈ I_r, μ.real (E' s ∩ T) := by
      rw [show E₁ ∩ T = (⋃ s ∈ I_r, E' s) ∩ T from congrArg (· ∩ T) hunion_r, Set.iUnion₂_inter]
      exact measureReal_biUnion_finset
        (fun s₁ hs₁ s₂ hs₂ hne ↦ (hdisj_r hs₁ hs₂ hne).mono Set.inter_subset_left
          Set.inter_subset_left)
        (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
    let g := G_grow - 1
    have hG_eq : g + 1 = G_grow := Nat.sub_add_cancel (le_max_left 1 _)
    have hK_bound : (K_seed : ℝ) ≤ η'' ^ g * ((q_thresh : ℝ) / 2) := by
      have hK_le : (K_seed : ℝ) ≤ 4 + 2 * xm := by
        have hpow_le : xm ^ ((2 : ℝ) / 3 - τ / 8) ≤ xm := by
          nth_rw 2 [← Real.rpow_one xm]
          exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
        have hsub_le : (max 1 (Nat.ceil (xm ^ ((2 : ℝ) / 3 - τ / 8))) : ℝ) ≤ 2 + xm := by
          have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hm_pos.le ((2 : ℝ) / 3 - τ / 8))
          exact max_le (by linarith) (by linarith)
        dsimp [K_seed]; push_cast; linarith
      have hg_ge : c_grow₂ * Real.log xm - 1 ≤ (g : ℝ) := by
        have h1 : c_grow₂ * Real.log xm ≤ (G_grow : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
        rw [← hG_eq] at h1; push_cast at h1; linarith
      have hη_pow : (1 / η'') * xm ^ 2 ≤ η'' ^ g := by
        have hlogη : 0 < Real.log η'' := Real.log_pos hη''1
        rw [← Real.rpow_natCast η'' g, Real.rpow_def_of_pos (by linarith : 0 < η'')]
        have hexp_ge : Real.log η'' * (c_grow₂ * Real.log xm - 1) ≤ Real.log η'' * (g : ℝ) :=
          mul_le_mul_of_nonneg_left hg_ge hlogη.le
        have h_eq : Real.exp (Real.log η'' * (c_grow₂ * Real.log xm - 1)) = (1 / η'') * xm ^ 2 := by
          rw [mul_sub, mul_one, Real.exp_sub, Real.exp_log (by linarith : 0 < η''),
            show Real.log η'' * (c_grow₂ * Real.log xm) = Real.log xm * 2 by
              dsimp [c_grow₂]; field_simp [hlogη.ne],
            ← Real.rpow_def_of_pos hm_pos, Real.rpow_two, div_eq_mul_inv, one_div, mul_comm]
        exact h_eq.symm.trans_le (Real.exp_le_exp.mpr hexp_ge)
      have hqt1 : (1 / 2 : ℝ) ≤ (q_thresh : ℝ) / 2 := by
        have : (1 : ℝ) ≤ (q_thresh : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ q_thresh)
        linarith
      calc (K_seed : ℝ) ≤ 4 + 2 * xm := hK_le
        _ ≤ (1 / (2 * η'')) * xm ^ 2 := hquad_n
        _ = ((1 / η'') * xm ^ 2) * (1 / 2) := by field_simp
        _ ≤ η'' ^ g * ((q_thresh : ℝ) / 2) := mul_le_mul hη_pow hqt1 (by norm_num) (by positivity)
    have htail_coef : (G_grow : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_thresh : ℝ) / 2)) ≤
        xm ^ (-(K_exp + 2)) := by
      have hG_le_m : (G_grow : ℝ) ≤ xm := by
        have h1 : (G_grow : ℝ) ≤ 1 + c_grow₂ * Real.log xm := by
          dsimp [G_grow]; push_cast
          have hlog_nn : 0 ≤ Real.log xm := Real.log_nonneg hm_ge1
          have hc := Nat.ceil_lt_add_one (mul_nonneg hc_grow₂.le hlog_nn)
          exact max_le (by linarith [mul_nonneg hc_grow₂.le hlog_nn]) (by linarith)
        linarith [hcg_le]
      have hqt_lb : c_q * Real.log xm ≤ (q_thresh : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      have hexp_le : Real.exp (-θ_g * (η' - η'') * ((q_thresh : ℝ) / 2)) ≤ xm ^ (-(K_exp + 3)) := by
        rw [Real.rpow_def_of_pos hm_pos]
        refine Real.exp_le_exp.mpr ?_
        have hpos_p : 0 < θ_g * (η' - η'') := mul_pos hθg (sub_pos.mpr hη''_lt)
        have hmul := mul_le_mul_of_nonneg_left (show c_q * Real.log xm / 2 ≤ (q_thresh : ℝ) / 2 by
          linarith) hpos_p.le
        have heq : θ_g * (η' - η'') * (c_q * Real.log xm / 2) = (K_exp + 3) * Real.log xm := by
          dsimp [c_q]; field_simp [hpos_p.ne']
        linarith
      calc (G_grow : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_thresh : ℝ) / 2))
          ≤ xm * xm ^ (-(K_exp + 3)) := mul_le_mul hG_le_m hexp_le (Real.exp_pos _).le hm_pos.le
        _ = xm ^ (-(K_exp + 2)) := by
            nth_rw 1 [← Real.rpow_one xm]; rw [← Real.rpow_add hm_pos]; congr 1; ring
    have hterm : ∀ s ∈ I_r, μ.real (E' s ∩ S₂) ≤ xm ^ (-(K_exp + 2)) * μ.real (E' s) := by
      intro s hsI
      by_cases hq_s : q_thresh ≤ s.totalQueue
      · obtain ⟨⟨σ₀, hb₀, ha₀, rfl⟩, -, -, -, hdet⟩ := hI_r s hsI
        have ha₀_a : AgreesOn st_a.A st_a.f σ₀ := by
          simpa [st_a, StubState.nextAttempt_def] using ha₀
        have hinv_s := (StubInv.runSteps (hσ_of_bal σ₀ hb₀) T₁ stop0 hinv_a ha₀_a).1
        have hV_s : ∀ c, (#((st_r σ₀).V_seen.filter (·.1 = c)) : ℝ) +
            (((g + 1) * K_seed : ℕ) : ℝ) ≤ δ_exp * xm := fun c ↦ by
          rw [hG_eq]
          have hb_v : #((st_r σ₀).V_seen \ st_a.V_seen) ≤ T₁ :=
            (runSteps_bounds T₁ stop0 σ₀ st_a).2.2.2.2.1
          have hsub : (st_r σ₀).V_seen.filter (·.1 = c) ⊆
              insert x (st₁.V_seen.filter (·.1 = c)) ∪ ((st_r σ₀).V_seen \ st_a.V_seen) := by
            intro z hz
            obtain ⟨hzV, hzc⟩ := Finset.mem_filter.mp hz
            by_cases hza : z ∈ st_a.V_seen
            · simp only [st_a, StubState.nextAttempt_def, pauseStubState_V_seen,
                Finset.mem_insert] at hza
              rcases hza with rfl | hz1
              · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
              · exact Finset.mem_union_left _
                  (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz1, hzc⟩))
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzV, hza⟩)
          have hle_nat : #((st_r σ₀).V_seen.filter (·.1 = c)) ≤
              #(st₁.V_seen.filter (·.1 = c)) + 1 + T₁ := by
            have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h2 := Finset.card_insert_le x (st₁.V_seen.filter (·.1 = c))
            omega
          have hcast : (#((st_r σ₀).V_seen.filter (·.1 = c)) : ℝ) ≤
              (#(st₁.V_seen.filter (·.1 = c)) : ℝ) + 1 + (T₁ : ℝ) := by exact_mod_cast hle_nat
          have hb := hV_bud c
          have hnn : (0 : ℝ) ≤ ((K_probe * L_cap : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        have hsub_S : E' (st_r σ₀) ∩ S₂ ⊆ E' (st_r σ₀) ∩
            {σ | ¬ K_seed ≤ (growRounds K_seed (g + 1) σ (st_r σ₀)).Q_cur.length ∧
              ((growRounds K_seed (g + 1) σ (st_r σ₀)).Q_cur.length : ℝ) <
                ((1 + η') / 2) ^ g * ((q_thresh : ℝ) / 2)} := fun σ ⟨hσE, _, hltK⟩ ↦ by
          have heq_r : st_r σ = st_r σ₀ := hdet σ hσE.1 hσE.2
          rw [Set.mem_inter_iff]
          refine ⟨hσE, ?_⟩
          rw [Set.mem_ofPred_eq, hG_eq, ← heq_r]
          exact ⟨not_le.mpr hltK, (Nat.cast_lt.mpr hltK).trans_le hK_bound⟩
        have htb := growRounds_succ_from_queue_tail_bound hνB hη1 hη32 hθg hεc.1.le hmgf_le hdeg_sub
          (fun A f V h' hf hA hV hh' ↦ (hloc_full h'.1.1 A f V h' hf hA hV hh').2.1)
          (fun A f V h' hf hA hV hh' ↦ (hloc_full h'.1.1 A f V h' hf hA hV hh').2.2.1)
          K_seed g q_thresh (st_r σ₀) hinv_s hq_s hV_s
        dsimp only at htb
        have htail_coef' : ((g + 1 : ℕ) : ℝ) *
            Real.exp (-θ_g * (η' - η'') * ((q_thresh : ℝ) / 2)) ≤ xm ^ (-(K_exp + 2)) := by
          rwa [hG_eq]
        exact (measureReal_mono hsub_S (measure_ne_top _ _)).trans
          (htb.trans (mul_le_mul_of_nonneg_right htail_coef' measureReal_nonneg))
      · have hemp : E' s ∩ S₂ = ∅ := by
          ext σ; simp only [E', S₂, Set.mem_inter_iff, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hσE, hq, -⟩
          exact hq_s ((hI_r s hsI).2.2.2.2 σ hσE.1 hσE.2 ▸ hq)
        rw [hemp, measureReal_empty]; positivity
    rw [hdecomp S₂, show μ.real E₁ = ∑ s ∈ I_r, μ.real (E' s) by simpa using hdecomp Set.univ,
      Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hb3 : μ.real (E₁ ∩ {σ | (res σ).2.1 = 2 ∧ #(res σ).2.2 < M_unexp}) ≤
      (1 / 4 : ℝ) * xm ^ (-K_exp) * μ.real E₁ := by
    let S₃ := {σ | (res σ).2.1 = 2 ∧ #(res σ).2.2 < M_unexp}
    have hstep_s : ∀ σ, IsMacroBalancedMatching (deg n) θ σ → AgreesOn st_a.A st_a.f σ →
        st_a.A ⊆ (st_s σ).A ∧ AgreesOn st_a.A st_a.f (st_s σ).f ∧
        AgreesOn (st_s σ).A (st_s σ).f σ ∧ StubInv (st_s σ) ∧
        (∀ σ', IsMacroBalancedMatching (deg n) θ σ' →
          AgreesOn (st_s σ).A (st_s σ).f σ' → st_s σ' = st_s σ) := fun σ hb ha ↦ by
      have hσ := hσ_of_bal σ hb
      obtain ⟨hi_r, ha_r⟩ := StubInv.runSteps hσ T₁ stop0 hinv_a ha
      have haold_r := agreesOn_runSteps_of_agreesOn hσ T₁ stop0 hinv_a ha
      have hAs_r := (runSteps_bounds T₁ stop0 σ st_a).1
      obtain ⟨hAs_g, _, _, _, _, _, hi_s, haold_g, ha_s, -⟩ :=
        growRounds_spec K_seed G_grow hσ hi_r ha_r
      refine ⟨hAs_r.trans hAs_g, agreesOn_iff.mpr fun z hz ↦
        (agreesOn_iff.mp haold_g z (hAs_r hz)).trans (agreesOn_iff.mp haold_r z hz),
        ha_s, hi_s, fun σ' _ ha' ↦ ?_⟩
      have ha_r' : AgreesOn (st_r σ).A (st_r σ).f σ' := agreesOn_iff.mpr fun z hz ↦
        (agreesOn_iff.mp ha' z (hAs_g hz)).trans (agreesOn_iff.mp haold_g z hz)
      have hcon_r : st_r σ' = st_r σ := runSteps_congr_of_agreesOn T₁ stop0 ha_r ha_r'
      dsimp only [st_s]; rw [hcon_r]
      exact growRounds_congr_of_agreesOn K_seed G_grow hσ hi_r ha_r ha'
    obtain ⟨I_s, hI_s, hdisj_s, hunion_s⟩ := balSet_fiber_partition (deg := deg n) (θ := θ)
      (A₀ := st_a.A) (f₀ := st_a.f) st_s
      (fun σ hb ha ↦ (hstep_s σ hb ha).1)
      (fun σ hb ha ↦ (hstep_s σ hb ha).2.1)
      (fun σ hb ha ↦ (hstep_s σ hb ha).2.2.1)
      (fun σ hb ha σ' hb' ha' ↦ (hstep_s σ hb ha).2.2.2.2 σ' hb' ha')
    rw [hEa_eq] at hunion_s
    let E' (s : StubState (deg n)) := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn s.A s.f σ}
    have hdecomp (T : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n)))) :
        μ.real (E₁ ∩ T) = ∑ s ∈ I_s, μ.real (E' s ∩ T) := by
      rw [show E₁ ∩ T = (⋃ s ∈ I_s, E' s) ∩ T from congrArg (· ∩ T) hunion_s, Set.iUnion₂_inter]
      exact measureReal_biUnion_finset
        (fun s₁ hs₁ s₂ hs₂ hne ↦ (hdisj_s hs₁ hs₂ hne).mono Set.inter_subset_left
          Set.inter_subset_left)
        (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
    have hterm : ∀ s ∈ I_s, μ.real (E' s ∩ S₃) ≤
        (1 / 4 : ℝ) * xm ^ (-K_exp) * μ.real (E' s) := by
      intro s hsI
      by_cases hK_s : K_seed ≤ s.Q_cur.length
      · obtain ⟨⟨σ₀, hb₀, ha₀, rfl⟩, -, -, -, hdet⟩ := hI_s s hsI
        have hallow₀ : IsAllowedPartialMatching σ₀ :=
          (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb₀).1).1
        have hσ₀ := hσ_of_bal σ₀ hb₀
        have ha₀_a : AgreesOn st_a.A st_a.f σ₀ := by
          simpa [st_a, StubState.nextAttempt_def] using ha₀
        obtain ⟨hi_r0, ha_r0⟩ := StubInv.runSteps hσ₀ T₁ stop0 hinv_a ha₀_a
        have hcinv_r0 : StubCompInv σ₀ x (st_r σ₀) :=
          (stubCompInv_nextAttempt (by simpa [st_a, StubState.nextAttempt_def] using ha₀_a)
            x).runSteps hallow₀ T₁ stop0 hinv_a
        have hcinv_s0 : StubCompInv σ₀ x (st_s σ₀) :=
          hcinv_r0.growRounds K_seed G_grow hallow₀ hi_r0
        have hi_s0 := (hstep_s σ₀ hb₀ ha₀_a).2.2.2.1
        have hgen_s0 : (st_s σ₀).gen ≤ T₁ + G_grow := by
          have hg1 := (runSteps_bounds T₁ stop0 σ₀ st_a).2.2.2.2.2.2
          change (st_r σ₀).gen ≤ st_a.gen + T₁ at hg1
          have hg0 : st_a.gen = 0 := by simp [st_a, StubState.nextAttempt_def]
          have hg2 := (growRounds_spec K_seed G_grow hσ₀ hi_r0 ha_r0).2.2.2.2.2.1
          change (st_s σ₀).gen ≤ (st_r σ₀).gen + G_grow at hg2
          omega
        have hdist_s0 : ∀ h_root ∈ (st_s σ₀).Q_cur,
            ((ProbabilityTheory.torusLeeDist h_root.1.1 x.1 + 1 : ℕ) : ℝ) ≤
              Real.sqrt (T_2 : ℝ) := fun h_root hmem ↦ by
          have hd1 : ProbabilityTheory.torusLeeDist h_root.1.1 x.1 ≤ T₁ + G_grow := by
            rw [ProbabilityTheory.torusDist_comm]
            exact (hcinv_s0.torusDist_cur h_root hmem).trans hgen_s0
          have hd2 : ((ProbabilityTheory.torusLeeDist h_root.1.1 x.1 + 1 : ℕ) : ℝ) ≤
              ((T₁ + G_grow + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hd1 1
          exact hd2.trans hdist_n
        have hV_s0 : ∀ c, (#((st_s σ₀).V_seen.filter (·.1 = c)) : ℝ) +
            ((K_probe * L_cap : ℕ) : ℝ) ≤ δ_exp * xm := fun c ↦ by
          have hb_v1 := (runSteps_bounds T₁ stop0 σ₀ st_a).2.2.2.2.1
          have hb_v2 := (growRounds_spec K_seed G_grow hσ₀ hi_r0 ha_r0).2.2.2.2.1
          have hsub : (st_s σ₀).V_seen.filter (·.1 = c) ⊆
              insert x (st₁.V_seen.filter (·.1 = c)) ∪
                ((st_r σ₀).V_seen \ st_a.V_seen) ∪ ((st_s σ₀).V_seen \ (st_r σ₀).V_seen) := by
            intro z hz
            obtain ⟨hzV, hzc⟩ := Finset.mem_filter.mp hz
            by_cases hzr : z ∈ (st_r σ₀).V_seen
            · by_cases hza : z ∈ st_a.V_seen
              · simp only [st_a, StubState.nextAttempt_def, pauseStubState_V_seen,
                  Finset.mem_insert] at hza
                rcases hza with rfl | hz1
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_insert_self _ _))
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz1, hzc⟩)))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_sdiff.mpr ⟨hzr, hza⟩))
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzV, hzr⟩)
          have hle_nat : #((st_s σ₀).V_seen.filter (·.1 = c)) ≤
              #(st₁.V_seen.filter (·.1 = c)) + 1 + T₁ + G_grow * K_seed := by
            have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_right (Finset.card_union_le _ _) _))
            have h2 := Finset.card_insert_le x (st₁.V_seen.filter (·.1 = c))
            change #((st_r σ₀).V_seen \ st_a.V_seen) ≤ T₁ at hb_v1
            change #((st_s σ₀).V_seen \ (st_r σ₀).V_seen) ≤ G_grow * K_seed at hb_v2
            omega
          have hcast : (#((st_s σ₀).V_seen.filter (·.1 = c)) : ℝ) ≤
              (#(st₁.V_seen.filter (·.1 = c)) : ℝ) + 1 + (T₁ : ℝ) +
                ((G_grow * K_seed : ℕ) : ℝ) := by exact_mod_cast hle_nat
          linarith [hV_bud c]
        have hsp_f := hsp_n x.1 (st_s σ₀) hi_s0 hK_s hdist_s0 hV_s0
        have hsub_S : E' (st_s σ₀) ∩ S₃ ⊆ E' (st_s σ₀) ∩
            {σ | #((runMultiProbes hk3 θ B_max ν_crit T_2 L_cap x.1 (st_s σ₀).Q_cur σ
              (pauseStubState (st_s σ₀), ∅) K_probe).2 \
              (runMultiProbes hk3 θ B_max ν_crit T_2 L_cap x.1 (st_s σ₀).Q_cur σ
                (pauseStubState (st_s σ₀), ∅) K_probe).1.A) < M_unexp} := by
          intro σ ⟨hσE, hstat2, hltM⟩
          refine ⟨hσE, ?_⟩
          have heq_s : st_s σ = st_s σ₀ := hdet σ hσE.1 hσE.2
          by_cases hq0 : (st_r σ).totalQueue = 0
          · simp [res, vertexSpreadFromState, st_r, st_a, stop0, hq0] at hstat2
          by_cases hqs : (st_s σ).Q_cur.length < K_seed
          · simp [res, vertexSpreadFromState, st_s, st_r, st_a, stop0, hq0, hqs] at hstat2
          simp only [res, vertexSpreadFromState, st_s, st_r, st_a, stop0, hq0, hqs,
            ↓reduceIte] at hltM
          rwa [← heq_s]
        exact (measureReal_mono hsub_S (measure_ne_top _ _)).trans
          (hsp_f.trans (mul_le_mul_of_nonneg_right hexp_n measureReal_nonneg))
      · have hemp : E' s ∩ S₃ = ∅ := by
          ext σ; simp only [E', S₃, Set.mem_inter_iff, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hσE, hstat2, -⟩
          have heq_s : st_s σ = s := (hI_s s hsI).2.2.2.2 σ hσE.1 hσE.2
          by_cases hq0 : (st_r σ).totalQueue = 0
          · simp [res, vertexSpreadFromState, st_r, st_a, stop0, hq0] at hstat2
          by_cases hqs : (st_s σ).Q_cur.length < K_seed
          · simp [res, vertexSpreadFromState, st_s, st_r, st_a, stop0, hq0, hqs] at hstat2
          exact hK_s (heq_s ▸ not_lt.mp hqs)
        rw [hemp, measureReal_empty]; positivity
    rw [hdecomp S₃, show μ.real E₁ = ∑ s ∈ I_s, μ.real (E' s) by simpa using hdecomp Set.univ,
      Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsub_tot : E₁ ∩ {σ | (res σ).2.1 = 1 ∨ ((res σ).2.1 = 2 ∧ #(res σ).2.2 < M_unexp)} ⊆
      (E₁ ∩ {σ | 0 < (st_r σ).totalQueue ∧ (st_r σ).totalQueue < q_thresh}) ∪
      (E₁ ∩ {σ | q_thresh ≤ (st_r σ).totalQueue ∧ (st_s σ).Q_cur.length < K_seed}) ∪
      (E₁ ∩ {σ | (res σ).2.1 = 2 ∧ #(res σ).2.2 < M_unexp}) := by
    intro σ ⟨hσE, hbad⟩
    rcases hbad with h1 | h2
    · by_cases hq0 : (st_r σ).totalQueue = 0
      · simp [res, vertexSpreadFromState, st_r, st_a, stop0, hq0] at h1
      by_cases hqs : (st_s σ).Q_cur.length < K_seed
      · by_cases hqt : (st_r σ).totalQueue < q_thresh
        · exact .inl (.inl ⟨hσE, Nat.pos_of_ne_zero hq0, hqt⟩)
        · exact .inl (.inr ⟨hσE, not_lt.mp hqt, hqs⟩)
      · simp [res, vertexSpreadFromState, st_s, st_r, st_a, stop0, hq0, hqs] at h1
    · exact .inr ⟨hσE, h2⟩
  have hm_pow_le : xm ^ (-(K_exp + 2)) ≤ (1 / 8 : ℝ) * xm ^ (-K_exp) := by
    rw [show -(K_exp + 2) = (-2 : ℝ) + -K_exp by ring, Real.rpow_add hm_pos]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm_pos.le _)
    have h64 : (8 : ℝ) ≤ xm ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith only [hx8]
    rw [Real.rpow_neg hm_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h64
  have hu := (measureReal_mono hsub_tot (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  have hm1' := hb1.trans (mul_le_mul_of_nonneg_right hm_pow_le measureReal_nonneg)
  have hm2' := hb2.trans (mul_le_mul_of_nonneg_right hm_pow_le measureReal_nonneg)
  refine (hu.trans (add_le_add (add_le_add hm1' hm2') hb3)).trans_eq ?_
  dsimp only [xm]
  ring


end PairMerge

end Papers.arxiv_2108_04112
