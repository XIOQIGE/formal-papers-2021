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

public import Papers.arxiv_2108_04112.SubtreeKernel

/-!
# Balanced-Fiber Single-Probe Reached Bound (`SubtreeProbeFiber`)

This module proves the backward inductive fiber lower bound `bfsProbe_fiber_ge_of_pos` and the
single-probe reached fiber lower bound `singleProbe_reached_fiber_ge` linking `greedyProbeChoice`
and `runSubtreeProbe` to `bfsReachProb` and `sum_bfsHistWeight_reached_ge`, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2108_04112.bfsProbe_fiber_ge_of_pos`: backward induction on remaining steps `rem`
  from any non-root hit-free lockstep state `ps`.
- `Papers.arxiv_2108_04112.singleProbe_reached_fiber_ge`: full single-probe balanced-fiber lower
  bound from `SubtreeProbeState.init (initSubtreeRoot st₀ h_root) h_root`.
- `Papers.arxiv_2108_04112.reached_witness_of_runSubtreeProbe`: extracts a fresh
  target-compartment degree-`≥ 1` vertex in `componentFinset σ h_root.1` whenever
  `ps_end.hit = false` and `ps_end.bfs.reached = true`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal

/-! ### 1. Algebraic and One-Step Coupling Helpers -/

section Helpers

private lemma max_sub_mul_max_sub_ge (p a err_step : ℝ) (r : ℕ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (herr : 0 ≤ err_step) :
    p * a - p * ((r : ℝ) * err_step) - err_step ≤
      max 0 (a - (r : ℝ) * err_step) * max 0 (p - err_step) := by
  by_cases hpe : p ≤ err_step
  · have h1 : p * a ≤ err_step := (mul_le_of_le_one_right hp0 ha1).trans hpe
    have h2 : 0 ≤ p * ((r : ℝ) * err_step) := by positivity
    have h3 : 0 ≤ max 0 (a - (r : ℝ) * err_step) * max 0 (p - err_step) :=
      mul_nonneg (le_max_left _ _) (le_max_left _ _)
    linarith only [h1, h2, h3]
  by_cases hae : a ≤ (r : ℝ) * err_step
  · have h1 : p * a ≤ p * ((r : ℝ) * err_step) := mul_le_mul_of_nonneg_left hae hp0
    have h2 : 0 ≤ max 0 (a - (r : ℝ) * err_step) * max 0 (p - err_step) :=
      mul_nonneg (le_max_left _ _) (le_max_left _ _)
    linarith only [h1, herr, h2]
  push Not at hpe hae
  rw [max_eq_right (sub_nonneg.mpr hae.le), max_eq_right (sub_nonneg.mpr hpe.le)]
  have hr1 : p * ((r : ℝ) * err_step) ≤ (r : ℝ) * err_step :=
    mul_le_of_le_one_left (by positivity) hp1
  have hr2 : 0 ≤ (r : ℝ) * err_step * err_step := by positivity
  nlinarith only [hp1, ha1, hpe, hae, herr, hr1, hr2]

private lemma runSubtreeProbe_const_succ' {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (choice : SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) → ℕ × (Fin d → ℤ))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (ps : SubtreeProbeState deg) (rem : ℕ) :
    runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps (rem + 1) =
      runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ
        (probeStepWith T_2 targetV choice σ ps) rem := by
  induction rem generalizing ps with
  | zero => simp [runSubtreeProbe_succ, runSubtreeProbe_zero]
  | succ rem ih =>
    conv_rhs => rw [runSubtreeProbe_succ]
    rw [runSubtreeProbe_succ, ih]

private lemma card_filter_V_seen_popKeepStep_le {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (k_keep : ℕ) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg)
    (c : CompartmentIdx d k) :
    #((popKeepStep k_keep σ st).V_seen.filter (·.1 = c)) ≤ #(st.V_seen.filter (·.1 = c)) + 1 := by
  have hsub : (popKeepStep k_keep σ st).V_seen.filter (·.1 = c) ⊆
      st.V_seen.filter (·.1 = c) ∪ ((popKeepStep k_keep σ st).V_seen \ st.V_seen) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    by_cases hxm : x ∈ st.V_seen
    · exact .inl ⟨hxm, hx.2⟩
    · exact .inr ⟨hx.1, hxm⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (st.V_seen.filter (·.1 = c))
    ((popKeepStep k_keep σ st).V_seen \ st.V_seen)
  have h3 := card_V_seen_sdiff_popKeepStep_le k_keep σ st
  omega

private lemma rolloverGen_V_seen {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) :
    st.rolloverGen.V_seen = st.V_seen := by
  rw [StubState.rolloverGen_def]
  split_ifs <;> rfl

private lemma rolloverGen_cur_next_len_eq {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {ps : SubtreeProbeState deg}
    (hcur : ps.st.Q_cur.length = ps.bfs.q_cur.length)
    (hnext : ps.st.Q_next.length = ps.bfs.q_next.length)
    (hgen : ps.st.gen = ps.bfs.gen) :
    ps.st.rolloverGen.Q_cur.length = ps.bfs.rolloverGen.q_cur.length ∧
      ps.st.rolloverGen.Q_next.length = ps.bfs.rolloverGen.q_next.length ∧
      ps.st.rolloverGen.gen = ps.bfs.rolloverGen.gen := by
  have hiff : (ps.st.Q_cur = [] ∧ ps.st.Q_next ≠ []) ↔
      (ps.bfs.q_cur = [] ∧ ps.bfs.q_next ≠ []) := by
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff,
      ← List.length_pos_iff_ne_nil, ← List.length_pos_iff_ne_nil, hcur, hnext]
  by_cases hr : ps.st.Q_cur = [] ∧ ps.st.Q_next ≠ []
  · have hr' := hiff.mp hr
    rw [StubState.rolloverGen_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h,
      BFSSeqState.rolloverGen_def, ite_eq_left_iff.mpr fun h ↦ absurd hr' h]
    exact ⟨hnext, rfl, congrArg (· + 1) hgen⟩
  · have hr' := mt hiff.mpr hr
    rw [StubState.rolloverGen_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr,
      BFSSeqState.rolloverGen_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr']
    exact ⟨hcur, hnext, hgen⟩

private lemma probeStepWith_greedy_step_pres {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    {ps : SubtreeProbeState deg} (hinv : StubInv ps.st) (hhit : ps.hit = false)
    (hdone : ps.bfs.done T_2 = false)
    (hcur : ps.st.Q_cur.length = ps.bfs.q_cur.length)
    (hnext : ps.st.Q_next.length = ps.bfs.q_next.length)
    (hgen : ps.st.gen = ps.bfs.gen)
    (hnon : bfsNonRoot ps.bfs)
    {c₀ : CompartmentIdx d k} (hc₀ : ps.c₀ = c₀) (hv : ps.vTarget = targetV c₀)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : Function.Involutive σ) (hagr : AgreesOn ps.st.A ps.st.f σ) :
    let choice := greedyProbeChoice hk3 θ B_max ν_crit
    let ps₁ := probeStepWith T_2 targetV choice σ ps
    ps₁.bfs = bfsStep T_2 (targetV c₀) (choice ps σ) ps.bfs ∧
    ps₁.c₀ = c₀ ∧ ps₁.vTarget = targetV c₀ ∧
    StubInv ps₁.st ∧ AgreesOn ps₁.st.A ps₁.st.f σ ∧
    ps.st.A ⊆ ps₁.st.A ∧ AgreesOn ps.st.A ps.st.f ps₁.st.f ∧
    (∀ c, #(ps₁.st.V_seen.filter (·.1 = c)) ≤ #(ps.st.V_seen.filter (·.1 = c)) + 1) ∧
    ps₁.st.Q_cur.length + ps₁.st.Q_next.length ≤ ps.st.Q_cur.length + ps.st.Q_next.length + B_max ∧
    (ps₁.hit = false →
      ps₁.st.Q_cur.length = ps₁.bfs.q_cur.length ∧
      ps₁.st.Q_next.length = ps₁.bfs.q_next.length ∧
      ps₁.st.gen = ps₁.bfs.gen ∧
      bfsNonRoot ps₁.bfs) := by
  intro choice ps₁
  have hnon_r : bfsNonRoot ps.bfs.rolloverGen := bfsNonRoot_rolloverGen hnon
  have hroot_f : ps.bfs.rolloverGen.isRoot = false :=
    BFSSeqState.isRoot_eq_false_of_forall (by rw [bfsNonRoot_def] at hnon_r; exact hnon_r.1)
  have hbs_f : (ps.hit || ps.bfs.done T_2) = false := by simp [hhit, hdone]
  have hps₁_eq : ps₁ = ⟨popKeepStep (choice ps σ).1 σ ps.st.rolloverGen, hitStep σ ps.st,
      bfsPopStep T_2 (targetV c₀) (choice ps σ) ps.bfs.rolloverGen, ps.c₀, ps.vTarget⟩ := by
    dsimp only [ps₁]
    rw [probeStepWith_def, subtreeProbeStep_def, ite_eq_right_iff.mpr (by simp [hbs_f])]
    simp only [nextAnchorComp_of_not_root _ hroot_f, hroot_f, Bool.false_eq_true, ↓reduceIte, hv]
  have hbfs_eq : ps₁.bfs = bfsStep T_2 (targetV c₀) (choice ps σ) ps.bfs := by
    rw [hps₁_eq, bfsStep_def, ite_eq_right_iff.mpr (by simp [hdone])]
  have hinv_r : StubInv ps.st.rolloverGen := hinv.rolloverGen
  have hagr_r : AgreesOn ps.st.rolloverGen.A ps.st.rolloverGen.f σ := by
    simpa [StubState.rolloverGen_A, StubState.rolloverGen_f] using hagr
  have hst_eq : ps₁.st = popKeepStep (choice ps σ).1 σ ps.st.rolloverGen := by rw [hps₁_eq]
  have hinv₁ : StubInv ps₁.st := hst_eq ▸ hinv_r.popKeepStep _ hσ hagr_r
  have hagr₁ : AgreesOn ps₁.st.A ps₁.st.f σ :=
    hst_eq ▸ agreesOn_popKeepStep_of_agreesOn _ hσ hagr_r
  have hA_sub₁ : ps.st.A ⊆ ps₁.st.A := by
    rw [hst_eq]; exact (A_subset_popKeepStep _ σ _).trans' (by simp)
  have hA_old₁ : AgreesOn ps.st.A ps.st.f ps₁.st.f := by
    rw [hst_eq]
    simpa [StubState.rolloverGen_A, StubState.rolloverGen_f] using
      agreesOn_old_popKeepStep (choice ps σ).1 hσ hinv_r hagr_r
  have hV_le₁ : ∀ c, #(ps₁.st.V_seen.filter (·.1 = c)) ≤ #(ps.st.V_seen.filter (·.1 = c)) + 1 :=
    fun c ↦ by
      rw [hst_eq]
      simpa [rolloverGen_V_seen] using
        card_filter_V_seen_popKeepStep_le (choice ps σ).1 σ ps.st.rolloverGen c
  have hroll := rolloverGen_cur_next_len_eq hcur hnext hgen
  have hbfs_cur_ne : ps.bfs.rolloverGen.q_cur ≠ [] := by
    have hnot_empty : ¬ (ps.bfs.q_cur.isEmpty ∧ ps.bfs.q_next.isEmpty) := fun h ↦ by
      have := hdone; simp [BFSSeqState.done_def, h.1, h.2] at this
    by_cases hc : ps.bfs.q_cur = []
    · have hn : ps.bfs.q_next ≠ [] := fun hn' ↦
        hnot_empty ⟨List.isEmpty_iff.mpr hc, List.isEmpty_iff.mpr hn'⟩
      rw [BFSSeqState.rolloverGen_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc, hn⟩ h]
      exact hn
    · have hr' : ¬ (ps.bfs.q_cur = [] ∧ ps.bfs.q_next ≠ []) := fun h ↦ hc h.1
      rw [BFSSeqState.rolloverGen_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr']
      exact hc
  obtain ⟨⟨u, parentPos⟩, bfs_rest, hbfs_q⟩ := List.ne_nil_iff_exists_cons.mp hbfs_cur_ne
  have hst_cur_ne : ps.st.rolloverGen.Q_cur ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, hroll.1, hbfs_q]; simp
  obtain ⟨h', st_rest, hst_q⟩ := List.ne_nil_iff_exists_cons.mp hst_cur_ne
  have hrest_len : st_rest.length = bfs_rest.length := by
    have h1 := hroll.1
    rw [hst_q, hbfs_q, List.length_cons, List.length_cons] at h1; omega
  have hq_le₁ : ps₁.st.Q_cur.length + ps₁.st.Q_next.length ≤
      ps.st.Q_cur.length + ps.st.Q_next.length + B_max := by
    have hr_sum : ps.st.rolloverGen.Q_cur.length + ps.st.rolloverGen.Q_next.length =
        ps.st.Q_cur.length + ps.st.Q_next.length := by
      simpa [StubState.totalQueue_def] using ps.st.rolloverGen_totalQueue
    rw [← hr_sum, hst_eq, popKeepStep_def, hst_q]; dsimp only
    split_ifs
    · simp only [List.length_append, List.length_take, List.length_cons]
      have hB : (choice ps σ).1 ≤ B_max := greedyProbeChoice_le hk3 θ B_max ν_crit ps σ
      omega
    · simp only [List.length_cons]
      have h1 := List.length_erase_le (l := st_rest) (a := σ h')
      have h2 := List.length_erase_le (l := ps.st.rolloverGen.Q_next) (a := σ h')
      omega
  refine ⟨hbfs_eq, by rw [hps₁_eq, hc₀], by rw [hps₁_eq, hv], hinv₁, hagr₁, hA_sub₁, hA_old₁,
    hV_le₁, hq_le₁, fun hhit₁ ↦ ?_⟩
  have hno_coll : σ h' ∉ st_rest ++ ps.st.rolloverGen.Q_next := by
    have h1 : hitStep σ ps.st = false := by rwa [hps₁_eq] at hhit₁
    rwa [hitStep_def, hst_q, decide_eq_false_iff_not] at h1
  have hno_rest : σ h' ∉ st_rest := fun hm ↦ hno_coll (List.mem_append_left _ hm)
  have hno_next : σ h' ∉ ps.st.rolloverGen.Q_next :=
    fun hm ↦ hno_coll (List.mem_append_right _ hm)
  have hgen₁ : ps₁.st.gen = ps₁.bfs.gen := by
    rw [hps₁_eq]; dsimp only
    rw [popKeepStep_gen, bfsPopStep_gen, hroll.2.2]
  have hnon₁ : bfsNonRoot ps₁.bfs := by
    rw [hbfs_eq]; exact bfsNonRoot_bfsStep T_2 (targetV c₀) (choice ps σ) hnon
  refine ⟨?_, ?_, hgen₁, hnon₁⟩
  · by_cases hk1 : 1 ≤ (choice ps σ).1
    · have hcoup := greedyProbeChoice_hcoup hk3 θ B_max ν_crit ps σ
      rw [hst_q] at hcoup
      obtain ⟨hne, hnotV, _, _⟩ := hcoup hk1
      have hfresh : σ h' ≠ h' ∧ (σ h').1 ∉ ps.st.rolloverGen.V_seen := ⟨hne, hnotV⟩
      rw [hps₁_eq]; dsimp only
      rw [popKeepStep_def, hst_q, bfsPopStep_def, hbfs_q]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hfresh h]
      exact hrest_len
    · have hb_cur :
          (bfsPopStep T_2 (targetV c₀) (choice ps σ) ps.bfs.rolloverGen).q_cur =
            bfs_rest := by
        rw [bfsPopStep_def, hbfs_q]
      rw [hps₁_eq]; dsimp only
      rw [popKeepStep_def, hst_q, hb_cur]; dsimp only
      split_ifs
      · exact hrest_len
      · rw [List.erase_of_not_mem hno_rest]; exact hrest_len
  · by_cases hk1 : 1 ≤ (choice ps σ).1
    · have hcoup := greedyProbeChoice_hcoup hk3 θ B_max ν_crit ps σ
      rw [hst_q] at hcoup
      obtain ⟨hne, hnotV, hstep_le, _⟩ := hcoup hk1
      have hfresh : σ h' ≠ h' ∧ (σ h').1 ∉ ps.st.rolloverGen.V_seen := ⟨hne, hnotV⟩
      have hdeg_le : (choice ps σ).1 ≤ deg (σ h').1 - 1 := by
        have := hstep_le
        rw [stepOffspring_def, ite_eq_left_iff.mpr fun h ↦ absurd hfresh h] at this
        exact this.trans (min_le_left _ _)
      have htake_len : ((vertexHalfEdgesOther deg (σ h')).take (choice ps σ).1).length =
          (choice ps σ).1 := by
        rw [List.length_take, length_vertexHalfEdgesOther]; exact min_eq_left hdeg_le
      have hb_next :
          (bfsPopStep T_2 (targetV c₀) (choice ps σ) ps.bfs.rolloverGen).q_next.length =
            ps.bfs.rolloverGen.q_next.length + (choice ps σ).1 := by
        rw [bfsPopStep_def, hbfs_q]; dsimp only
        split_ifs <;> simp
      rw [hps₁_eq]; dsimp only
      rw [popKeepStep_def, hst_q, hb_next]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hfresh h]
      simp only [List.length_append, htake_len, hroll.2.1]
    · have hk0 : (choice ps σ).1 = 0 := by omega
      have hb_next :
          (bfsPopStep T_2 (targetV c₀) (choice ps σ) ps.bfs.rolloverGen).q_next =
            ps.bfs.rolloverGen.q_next := by
        rw [bfsPopStep_def, hbfs_q]; dsimp only
        split_ifs <;> simp [hk0]
      rw [hps₁_eq]; dsimp only
      rw [popKeepStep_def, hst_q, hk0, hb_next]; dsimp only
      split_ifs
      · simp only [List.take_zero, List.append_nil, hroll.2.1]
      · rw [List.erase_of_not_mem hno_next, hroll.2.1]

end Helpers

/-! ### 2. Backward Induction for Positive Step Counts (`bfsProbe_fiber_ge_of_pos`) -/

section BackwardProbeInduction

/-- **Backward inductive fiber lower bound**: from any hit-free lockstep state `ps` with
`bfsNonRoot ps.bfs` and remaining step budget `rem`, running `rem` steps of `greedyProbeChoice`
reaches `ps.bfs.reached = true` without collision with conditional probability at least
`(bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem ps.bfs - rem * err_step) * μ.real E`. -/
theorem bfsProbe_fiber_ge_of_pos {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} {θ μ_D δ_exp ε_A : ℝ} (hμD : 0 < μ_D)
    {B_max : ℕ} (hB2 : 2 ≤ B_max) {ν_sub : Measure ℕ} [IsProbabilityMeasure ν_sub]
    (hνB : ν_sub (Set.Ioi B_max) = 0) (hsup : 1 < offspringMean ν_sub)
    (hm_pos : (0 : ℝ) < (m : ℝ))
    (hm_peel : ∀ r < B_max, 0 < ν_sub.real (Set.Ioi r) →
      16 * (B_max : ℝ) / (μ_D * (m : ℝ)) ≤
        (1 - 1 / offspringMean ν_sub) * (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)))
    (hdeg_sub : ∀ c S, S ⊆ compartmentFinset d k m c → (#S : ℝ) ≤ δ_exp * (m : ℝ) →
      ∑ x ∈ S, (deg x : ℝ) ≤ ε_A * (m : ℝ))
    (htail_all : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (·.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) → h' ∉ A →
      ∀ (r : ℕ) (j : CompartmentIdx d k), j ∈ ProbabilityTheory.torusBall h'.1.1 1 →
        (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ≤
          (compartmentModelMeasure deg).real
            ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩
              {σ | σ h' ≠ h' ∧ (σ h').1 ∉ V_seen ∧ (σ h').1.1 = j ∧
                r < stepOffspring deg σ A V_seen B_max h'}))
    (hsub_all : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (·.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) → h' ∉ A →
      ∀ S : Finset (SimpleGraph.HalfEdge deg),
        (compartmentModelMeasure deg).real
            ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩ {σ | σ h' ∈ S}) ≤
          (8 * ((#S : ℝ) + 1) / (μ_D * (m : ℝ))) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (T_2 L_cap : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ) (c₀ : CompartmentIdx d k)
    (rem : ℕ) (ps : SubtreeProbeState deg)
    (hinv : StubInv ps.st) (hhit : ps.hit = false)
    (hcur : ps.st.Q_cur.length = ps.bfs.q_cur.length)
    (hnext : ps.st.Q_next.length = ps.bfs.q_next.length)
    (hgen : ps.st.gen = ps.bfs.gen)
    (hnon : bfsNonRoot ps.bfs)
    (hc₀ : ps.c₀ = c₀) (hv : ps.vTarget = targetV c₀)
    (hV_bd : ∀ c, (#(ps.st.V_seen.filter (·.1 = c)) : ℝ) + (rem : ℝ) ≤ δ_exp * (m : ℝ))
    (hq_bd : ps.st.Q_cur.length + ps.st.Q_next.length + rem * B_max ≤ 1 + L_cap * B_max) :
    let μ := compartmentModelMeasure deg
    let ν_crit := criticalThinnedLaw ν_sub
    let E := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps.st.A ps.st.f σ}
    let choice := greedyProbeChoice hk3 θ B_max ν_crit
    let err_step : ℝ :=
      (16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) + 8 * ((L_cap * B_max + 2 : ℕ) : ℝ)) /
        (μ_D * (m : ℝ))
    (bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem ps.bfs - (rem : ℝ) * err_step) *
        μ.real E ≤
      μ.real (E ∩ {σ |
        (runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps rem).hit = false ∧
        (runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps rem).bfs.reached = true}) := by
  induction rem generalizing ps with
  | zero =>
    intro μ ν_crit E choice err_step
    simp only [Nat.cast_zero, zero_mul, sub_zero, bfsReachProb_zero, runSubtreeProbe_zero, hhit,
      true_and]
    by_cases hreach : ps.bfs.reached = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hreach h, one_mul]
      exact (congrArg μ.real (by ext σ; simp [hreach])).le
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hreach, zero_mul]
      exact measureReal_nonneg
  | succ rem ih =>
    intro μ ν_crit E choice err_step
    classical
    have herr_nn : 0 ≤ err_step := by dsimp only [err_step]; positivity
    by_cases hdone : ps.bfs.done T_2 = true
    · have hrun_eq : ∀ σ, runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps (rem + 1) = ps := by
        intro σ
        induction (rem + 1) with
        | zero => rw [runSubtreeProbe_zero]
        | succ n ihn =>
          rw [runSubtreeProbe_succ, ihn, probeStepWith_def, subtreeProbeStep_def,
            ite_eq_left_iff.mpr fun h ↦ absurd (by simp [hdone]) h]
      rw [bfsReachProb_of_done _ _ _ (rem + 1) hdone]
      simp_rw [hrun_eq, hhit, true_and]
      by_cases hreach : ps.bfs.reached = true
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hreach h]
        have heq_set : E ∩ {σ : Equiv.Perm (SimpleGraph.HalfEdge deg) | ps.bfs.reached = true} =
            E := by ext σ; simp [hreach]
        rw [heq_set]
        refine mul_le_of_le_one_left measureReal_nonneg ?_
        have hrem_nn : 0 ≤ ((rem + 1 : ℕ) : ℝ) * err_step :=
          mul_nonneg (Nat.cast_nonneg _) herr_nn
        linarith only [hrem_nn]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hreach]
        have hle0 : 0 - ((rem + 1 : ℕ) : ℝ) * err_step ≤ 0 := by
          have hrem_nn : 0 ≤ ((rem + 1 : ℕ) : ℝ) * err_step :=
            mul_nonneg (Nat.cast_nonneg _) herr_nn
          linarith only [hrem_nn]
        exact (mul_nonpos_of_nonpos_of_nonneg hle0 measureReal_nonneg).trans measureReal_nonneg
    have hdone_f : ps.bfs.done T_2 = false := Bool.eq_false_iff.mpr hdone
    have hroll := rolloverGen_cur_next_len_eq hcur hnext hgen
    have hbfs_cur_ne : ps.bfs.rolloverGen.q_cur ≠ [] := by
      have hnot_empty : ¬ (ps.bfs.q_cur.isEmpty ∧ ps.bfs.q_next.isEmpty) := fun h ↦ by
        have := hdone_f; simp [BFSSeqState.done_def, h.1, h.2] at this
      by_cases hc : ps.bfs.q_cur = []
      · have hn : ps.bfs.q_next ≠ [] := fun hn' ↦
          hnot_empty ⟨List.isEmpty_iff.mpr hc, List.isEmpty_iff.mpr hn'⟩
        rw [BFSSeqState.rolloverGen_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc, hn⟩ h]
        exact hn
      · have hr' : ¬ (ps.bfs.q_cur = [] ∧ ps.bfs.q_next ≠ []) := fun h ↦ hc h.1
        rw [BFSSeqState.rolloverGen_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr']
        exact hc
    have hst_cur_ne : ps.st.rolloverGen.Q_cur ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, hroll.1, List.length_pos_iff_ne_nil]; exact hbfs_cur_ne
    obtain ⟨h', rest, hQ⟩ := List.ne_nil_iff_exists_cons.mp hst_cur_ne
    have hinv_r : StubInv ps.st.rolloverGen := hinv.rolloverGen
    have hh'_not_A : h' ∉ ps.st.A := by
      simpa [StubState.rolloverGen_A] using hinv_r.A_disj_Q_cur h' (hQ ▸ List.mem_cons_self)
    have hV_cur : ∀ c, (#(ps.st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ) := fun c ↦ by
      have h1 := hV_bd c
      have hnn : (0 : ℝ) ≤ ((rem + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith only [h1, hnn]
    have hA_cap : ∀ c, (#(ps.st.A.filter (·.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ) :=
      card_A_filter_le_of_V_seen_cap hdeg_sub hinv hV_cur
    have htail_loc : ∀ (r : ℕ) (j : CompartmentIdx d k), j ∈ ProbabilityTheory.torusBall h'.1.1 1 →
        (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) * μ.real E ≤
          μ.real (E ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ ps.st.V_seen ∧ (σ h').1.1 = j ∧
            r < stepOffspring deg σ ps.st.A ps.st.V_seen B_max h'}) :=
      htail_all ps.st.A ps.st.f ps.st.V_seen h' hinv.f_closed hA_cap hV_cur hh'_not_A
    have hsub_loc : ∀ S : Finset (SimpleGraph.HalfEdge deg),
        μ.real (E ∩ {σ | σ h' ∈ S}) ≤ (8 * ((#S : ℝ) + 1) / (μ_D * (m : ℝ))) * μ.real E :=
      hsub_all ps.st.A ps.st.f ps.st.V_seen h' hinv.f_closed hA_cap hV_cur hh'_not_A
    have hq_loc : ps.st.Q_cur.length + ps.st.Q_next.length ≤ 1 + L_cap * B_max := by omega
    obtain ⟨h_pos_out, h_zero_out⟩ :=
      measureReal_greedy_outcomes hk3 hμD hB2 hνB hsup hm_pos hm_peel ps hinv hhit hQ htail_loc
        hsub_loc L_cap hq_loc
    have _ : IsProbabilityMeasure ν_crit :=
      isProbabilityMeasure_criticalThinnedLaw ν_sub hsup.le
    have hν_crit_B : ν_crit (Set.Ioi B_max) = 0 := criticalThinnedLaw_Ioi_eq_zero ν_sub hνB
    let GoodEnd : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
      {σ | (runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps (rem + 1)).hit = false ∧
        (runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps (rem + 1)).bfs.reached = true}
    let F : Equiv.Perm (SimpleGraph.HalfEdge deg) → StubState deg :=
      fun σ ↦ (probeStepWith T_2 targetV choice σ ps).st
    have hallow_of_bal : ∀ σ, IsMacroBalancedMatching deg θ σ → IsAllowedPartialMatching σ :=
      fun σ hb ↦ (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1
    have hstep_pres (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
        (hb : IsMacroBalancedMatching deg θ σ) (ha : AgreesOn ps.st.A ps.st.f σ) :=
      probeStepWith_greedy_step_pres hk3 θ B_max ν_crit T_2 targetV hinv hhit hdone_f hcur hnext
        hgen hnon hc₀ hv (isAllowedPartialMatching_iff.mp (hallow_of_bal σ hb)).1 ha
    have hchoice_congr : ps.hit = false → ps.bfs.done T_2 = false →
        match ps.st.rolloverGen.Q_cur with
        | [] => ∀ σ σ', choice ps σ' = choice ps σ
        | h'' :: _ => ∀ σ σ', σ' h'' = σ h'' → choice ps σ' = choice ps σ := by
      intro _ _
      rw [hQ]
      intro σ σ' heq
      have hc := greedyProbeChoice_congr hk3 θ B_max ν_crit ps σ σ'
      rw [hQ] at hc
      exact hc heq
    have hF_det : ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn ps.st.A ps.st.f σ →
        ∀ σ', IsMacroBalancedMatching deg θ σ' → AgreesOn (F σ).A (F σ).f σ' → F σ' = F σ := by
      intro σ hb ha σ' _ ha'
      have heq_on : ∀ x ∈ (probeStepWith T_2 targetV choice σ ps).st.A, σ' x = σ x :=
        fun x hx ↦ (agreesOn_iff.mp ha' x hx).trans
          (agreesOn_iff.mp (hstep_pres σ hb ha).2.2.2.2.1 x hx).symm
      exact congrArg SubtreeProbeState.st (probeStepWith_congr_of_eqOn T_2 targetV choice
        (fun h1 h2 ↦ by
          have hc := hchoice_congr h1 h2
          rw [hQ] at hc ⊢
          exact fun heq ↦ hc σ σ' heq) heq_on)
    obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition F
      (fun σ hb ha ↦ (hstep_pres σ hb ha).2.2.2.2.2.1)
      (fun σ hb ha ↦ (hstep_pres σ hb ha).2.2.2.2.2.2.1)
      (fun σ hb ha ↦ (hstep_pres σ hb ha).2.2.2.2.1) hF_det
    let E' (st₁ : StubState deg) : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
      {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st₁.A st₁.f σ}
    have hfiber_const : ∀ st₁ ∈ I, ∀ σ₀ σ,
        IsMacroBalancedMatching deg θ σ₀ → AgreesOn ps.st.A ps.st.f σ₀ → F σ₀ = st₁ →
        IsMacroBalancedMatching deg θ σ → AgreesOn st₁.A st₁.f σ →
        σ h' = σ₀ h' ∧ choice ps σ = choice ps σ₀ ∧ hitStep σ ps.st = hitStep σ₀ ps.st ∧
          probeStepWith T_2 targetV choice σ ps = probeStepWith T_2 targetV choice σ₀ ps := by
      intro st₁ _ σ₀ σ hb₀ ha₀ hF0 _ ha
      have hA_h' : h' ∈ st₁.A := by
        rw [← hF0]
        dsimp only [F]
        have hstop_f : (ps.hit || ps.bfs.done T_2) = false := by simp [hhit, hdone_f]
        rw [probeStepWith_def, subtreeProbeStep_def, ite_eq_right_iff.mpr (by simp [hstop_f])]
        dsimp only
        rw [popKeepStep_def, hQ]; dsimp only
        split_ifs <;> exact Finset.mem_insert_self _ _
      have hσ_h' : σ h' = σ₀ h' :=
        (agreesOn_iff.mp ha h' hA_h').trans
          (agreesOn_iff.mp (hF0 ▸ (hstep_pres σ₀ hb₀ ha₀).2.2.2.2.1) h' hA_h').symm
      have hch_eq : choice ps σ = choice ps σ₀ := by
        have hc := greedyProbeChoice_congr hk3 θ B_max ν_crit ps σ₀ σ
        rw [hQ] at hc
        exact hc hσ_h'
      have hhit_eq : hitStep σ ps.st = hitStep σ₀ ps.st := by
        simp only [hitStep_def, hQ, hσ_h']
      have hps_eq : probeStepWith T_2 targetV choice σ ps =
          probeStepWith T_2 targetV choice σ₀ ps := by
        refine probeStepWith_congr_of_eqOn T_2 targetV choice
          (fun h1 h2 ↦ by
            have hc := hchoice_congr h1 h2
            rw [hQ] at hc ⊢
            exact fun heq ↦ hc σ₀ σ heq) fun x hx ↦ ?_
        have hx' : x ∈ st₁.A := hF0 ▸ hx
        exact (agreesOn_iff.mp ha x hx').trans
          (agreesOn_iff.mp (hF0 ▸ (hstep_pres σ₀ hb₀ ha₀).2.2.2.2.1) x hx').symm
      exact ⟨hσ_h', hch_eq, hhit_eq, hps_eq⟩
    have hbucket_ge : ∀ (kδ : ℕ × (Fin d → ℤ))
        (B_set : Set (Equiv.Perm (SimpleGraph.HalfEdge deg))),
        B_set = E ∩ {σ | choice ps σ = kδ ∧ hitStep σ ps.st = false} →
        max 0 (bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
            (bfsStep T_2 (targetV c₀) kδ ps.bfs) - (rem : ℝ) * err_step) * μ.real B_set ≤
          μ.real (B_set ∩ GoodEnd) := by
      intro kδ B_set hB_eq
      let coef := max 0 (bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
        (bfsStep T_2 (targetV c₀) kδ ps.bfs) - (rem : ℝ) * err_step)
      let I_b := I.filter fun st₁ ↦ ∃ σ ∈ E' st₁, choice ps σ = kδ ∧ hitStep σ ps.st = false
      have hIb_eq : ∀ st₁ ∈ I_b, E' st₁ ⊆ B_set := by
        intro st₁ hst₁ σ hσE'
        have hst₁_I := (Finset.mem_filter.mp hst₁).1
        obtain ⟨σw, hσw, hchw, hhitw⟩ := (Finset.mem_filter.mp hst₁).2
        obtain ⟨⟨σ₀, hb₀, ha₀, hF0⟩, hAsub, hAold, -, -⟩ := hI st₁ hst₁_I
        have hc1 := hfiber_const st₁ hst₁_I σ₀ σw hb₀ ha₀ hF0 hσw.1 hσw.2
        have hc2 := hfiber_const st₁ hst₁_I σ₀ σ hb₀ ha₀ hF0 hσE'.1 hσE'.2
        have hσE : σ ∈ E := ⟨hσE'.1, agreesOn_iff.mpr fun x hx ↦
          (agreesOn_iff.mp hσE'.2 x (hAsub hx)).trans (agreesOn_iff.mp hAold x hx)⟩
        rw [hB_eq]
        exact ⟨hσE, hc2.2.1.trans (hc1.2.1.symm.trans hchw),
          hc2.2.2.1.trans (hc1.2.2.1.symm.trans hhitw)⟩
      have hB_union : B_set = ⋃ st₁ ∈ I_b, E' st₁ := by
        ext σ
        simp only [Set.mem_iUnion, exists_prop]
        constructor
        · intro hσB
          have hσE : σ ∈ E := by rw [hB_eq] at hσB; exact hσB.1
          have hσU : σ ∈ ⋃ st₁ ∈ I, E' st₁ := hunion ▸ hσE
          rcases Set.mem_iUnion₂.mp hσU with ⟨st₁, hst₁, hσE'⟩
          rw [hB_eq] at hσB
          exact ⟨st₁, Finset.mem_filter.mpr ⟨hst₁, σ, hσE', hσB.2⟩, hσE'⟩
        · rintro ⟨st₁, hst₁, hσE'⟩
          exact hIb_eq st₁ hst₁ hσE'
      have hB_meas : μ.real B_set = ∑ st₁ ∈ I_b, μ.real (E' st₁) := by
        rw [hB_union]
        exact measureReal_biUnion_finset
          (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
          (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
      have hB_good : μ.real (B_set ∩ GoodEnd) = ∑ st₁ ∈ I_b, μ.real (E' st₁ ∩ GoodEnd) := by
        rw [hB_union, Set.iUnion₂_inter]
        exact measureReal_biUnion_finset
          (fun s₁ hs₁ s₂ hs₂ hne ↦ ((hdisj.subset (Finset.coe_subset.mpr
            (Finset.filter_subset _ _))) hs₁ hs₂ hne).mono
            Set.inter_subset_left Set.inter_subset_left)
          (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
      rw [hB_meas, hB_good, Finset.mul_sum]
      refine Finset.sum_le_sum fun st₁ hst₁ ↦ ?_
      have hst₁_I := (Finset.mem_filter.mp hst₁).1
      obtain ⟨σw, hσw, hchw, hhitw⟩ := (Finset.mem_filter.mp hst₁).2
      obtain ⟨⟨σ₀, hb₀, ha₀, hF0⟩, -, -, -, -⟩ := hI st₁ hst₁_I
      have hpres₀ := hstep_pres σ₀ hb₀ ha₀
      have hcw := hfiber_const st₁ hst₁_I σ₀ σw hb₀ ha₀ hF0 hσw.1 hσw.2
      let ps₁ := probeStepWith T_2 targetV choice σ₀ ps
      have hps₁_st : ps₁.st = st₁ := hF0
      have hps₁_hit : ps₁.hit = false := by
        have h1 : ps₁.hit = hitStep σ₀ ps.st := by
          simp [ps₁, probeStepWith_def, subtreeProbeStep_def, hhit, hdone_f]
        rw [h1, ← hcw.2.2.1, hhitw]
      have hps₁_bfs : ps₁.bfs = bfsStep T_2 (targetV c₀) kδ ps.bfs := by
        have hch_eq : greedyProbeChoice hk3 θ B_max ν_crit ps σ₀ = kδ := by
          dsimp only [choice] at hcw hchw
          exact hcw.2.1.symm.trans hchw
        rw [hpres₀.1, hch_eq]
      have hps₁_tail := hpres₀.2.2.2.2.2.2.2.2.2 hps₁_hit
      have hV_bd₁ : ∀ c, (#(ps₁.st.V_seen.filter (·.1 = c)) : ℝ) + (rem : ℝ) ≤ δ_exp * (m : ℝ) :=
        fun c ↦ by
          have h1 : (#(ps₁.st.V_seen.filter (·.1 = c)) : ℝ) ≤
              (#(ps.st.V_seen.filter (·.1 = c)) : ℝ) + 1 := by
            exact_mod_cast hpres₀.2.2.2.2.2.2.2.1 c
          have h2 := hV_bd c
          push_cast at h2
          linarith only [h1, h2]
      have hq_bd₁ : ps₁.st.Q_cur.length + ps₁.st.Q_next.length + rem * B_max ≤
          1 + L_cap * B_max := by
        have h1 : ps₁.st.Q_cur.length + ps₁.st.Q_next.length ≤
            ps.st.Q_cur.length + ps.st.Q_next.length + B_max := hpres₀.2.2.2.2.2.2.2.2.1
        have h2 := hq_bd
        rw [Nat.add_mul, one_mul] at h2
        omega
      have h_ih := ih ps₁ (hps₁_st ▸ hpres₀.2.2.2.1) hps₁_hit hps₁_tail.1 hps₁_tail.2.1
        hps₁_tail.2.2.1 hps₁_tail.2.2.2 hpres₀.2.1 hpres₀.2.2.1 hV_bd₁ hq_bd₁
      dsimp only at h_ih
      rw [hps₁_bfs, hps₁_st] at h_ih
      have hsub_good : E' st₁ ∩ {σ |
            (runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps₁ rem).hit = false ∧
            (runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps₁ rem).bfs.reached = true} ⊆
          E' st₁ ∩ GoodEnd := by
        intro σ ⟨hσE', hpf⟩
        refine ⟨hσE', ?_⟩
        dsimp only [GoodEnd, Set.mem_ofPred_eq]
        rw [runSubtreeProbe_const_succ']
        have hcσ := hfiber_const st₁ hst₁_I σ₀ σ hb₀ ha₀ hF0 hσE'.1 hσE'.2
        rwa [hcσ.2.2.2]
      have h_ih' : coef * μ.real (E' st₁) ≤ μ.real (E' st₁ ∩ GoodEnd) := by
        by_cases hneg : bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
            (bfsStep T_2 (targetV c₀) kδ ps.bfs) - (rem : ℝ) * err_step ≤ 0
        · dsimp only [coef]
          rw [max_eq_left hneg, zero_mul]
          exact measureReal_nonneg
        · dsimp only [coef]
          rw [max_eq_right (le_of_not_ge hneg)]
          exact h_ih.trans (measureReal_mono hsub_good (measure_ne_top _ _))
      exact h_ih'
    let P_jk := ProbabilityTheory.torusBall h'.1.1 1 ×ˢ Finset.Icc 1 B_max
    let B_jk (p : CompartmentIdx d k × ℕ) : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
      E ∩ {σ | choice ps σ = (p.2, torusStepToLattice hk3 h'.1.1 p.1) ∧ hitStep σ ps.st = false}
    let B_0 : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
      E ∩ {σ | choice ps σ = (0, 0) ∧ hitStep σ ps.st = false}
    have hdisj_all : Disjoint (B_0 ∩ GoodEnd) (⋃ p ∈ P_jk, (B_jk p ∩ GoodEnd)) ∧
        (↑P_jk : Set (CompartmentIdx d k × ℕ)).PairwiseDisjoint (fun p ↦ B_jk p ∩ GoodEnd) := by
      refine ⟨Set.disjoint_left.mpr fun σ ⟨h1, _⟩ h2 ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
      · rcases Set.mem_iUnion₂.mp h2 with ⟨p, hp, ⟨⟨_, hch, _⟩, _⟩⟩
        have hch0 := h1.2.1
        rw [hch0] at hch
        have hp_k := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
        have h0 : (0 : ℕ) = p.2 := (Prod.ext_iff.mp hch).1
        omega
      · rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        refine Set.disjoint_left.mpr fun σ ⟨⟨_, h1, _⟩, _⟩ ⟨⟨_, h2, _⟩, _⟩ ↦ hne ?_
        have heq := h1.symm.trans h2
        exact Prod.ext (injOn_torusStepToLattice hk3 h'.1.1 hp₁.1 hp₂.1 (Prod.ext_iff.mp heq).2)
          (Prod.ext_iff.mp heq).1
    have hsub_all_good : (B_0 ∩ GoodEnd) ∪ (⋃ p ∈ P_jk, (B_jk p ∩ GoodEnd)) ⊆ E ∩ GoodEnd := by
      rintro σ (⟨⟨hσE, _⟩, hG⟩ | h2)
      · exact ⟨hσE, hG⟩
      · rcases Set.mem_iUnion₂.mp h2 with ⟨p, _, ⟨⟨hσE, _⟩, hG⟩⟩
        exact ⟨hσE, hG⟩
    have hmeas_sum : μ.real (B_0 ∩ GoodEnd) + ∑ p ∈ P_jk, μ.real (B_jk p ∩ GoodEnd) ≤
        μ.real (E ∩ GoodEnd) := by
      rw [← measureReal_biUnion_finset hdisj_all.2 (fun _ _ ↦ .of_discrete)
          (fun _ _ ↦ measure_ne_top _ _),
        ← measureReal_union hdisj_all.1 .of_discrete (measure_ne_top _ _)
          (measure_ne_top _ _)]
      exact measureReal_mono hsub_all_good (measure_ne_top _ _)
    have h0_ge : (ν_crit.real {0} * bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
          (bfsStep T_2 (targetV c₀) (0, 0) ps.bfs) -
          ν_crit.real {0} * ((rem : ℝ) * err_step) - err_step) * μ.real E ≤
        μ.real (B_0 ∩ GoodEnd) := by
      have ha0 : 0 ≤ bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
          (bfsStep T_2 (targetV c₀) (0, 0) ps.bfs) := bfsReachProb_nonneg _ _ _ _ _
      have ha1 : bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
          (bfsStep T_2 (targetV c₀) (0, 0) ps.bfs) ≤ 1 :=
        bfsReachProb_le_one ν_crit hν_crit_B _ _ _ _
      have hmul1 : max 0 (bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
            (bfsStep T_2 (targetV c₀) (0, 0) ps.bfs) - (rem : ℝ) * err_step) *
          (max 0 (ν_crit.real {0} - err_step) * μ.real E) ≤
          μ.real (B_0 ∩ GoodEnd) :=
        (mul_le_mul_of_nonneg_left h_zero_out (le_max_left _ _)).trans
          (hbucket_ge (0, 0) B_0 rfl)
      have h_alg := max_sub_mul_max_sub_ge (ν_crit.real {0})
        (bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
          (bfsStep T_2 (targetV c₀) (0, 0) ps.bfs))
        err_step rem measureReal_nonneg measureReal_le_one ha0 ha1 herr_nn
      exact (mul_le_mul_of_nonneg_right h_alg measureReal_nonneg).trans
        (by rw [mul_assoc]; exact hmul1)
    have hp_ge (p : CompartmentIdx d k × ℕ) (hp : p ∈ P_jk) :
        (stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h'.1.1 p.1) *
          bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
            (bfsStep T_2 (targetV c₀) (p.2, torusStepToLattice hk3 h'.1.1 p.1) ps.bfs) -
          stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h'.1.1 p.1) *
            ((rem : ℝ) * err_step)) * μ.real E ≤
        μ.real (B_jk p ∩ GoodEnd) := by
      have hp' := Finset.mem_product.mp hp
      have h2 := mul_le_mul_of_nonneg_left (h_pos_out p.1 hp'.1 p.2 hp'.2) (le_max_left (0 : ℝ)
        (bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
          (bfsStep T_2 (targetV c₀) (p.2, torusStepToLattice hk3 h'.1.1 p.1) ps.bfs) -
          (rem : ℝ) * err_step))
      have h3 := hbucket_ge (p.2, torusStepToLattice hk3 h'.1.1 p.1) (B_jk p) rfl
      refine (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg).trans
        (by rw [mul_assoc]; exact h2.trans h3)
      calc stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h'.1.1 p.1) *
            bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
              (bfsStep T_2 (targetV c₀) (p.2, torusStepToLattice hk3 h'.1.1 p.1) ps.bfs) -
            stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h'.1.1 p.1) *
              ((rem : ℝ) * err_step)
          = (bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
              (bfsStep T_2 (targetV c₀) (p.2, torusStepToLattice hk3 h'.1.1 p.1) ps.bfs) -
              (rem : ℝ) * err_step) *
            stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h'.1.1 p.1) := by ring
        _ ≤ max 0 (bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
              (bfsStep T_2 (targetV c₀) (p.2, torusStepToLattice hk3 h'.1.1 p.1) ps.bfs) -
              (rem : ℝ) * err_step) *
            stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h'.1.1 p.1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by
              rw [stepOutcomeProb_def]; exact mul_nonneg measureReal_nonneg measureReal_nonneg)
    have hsum_reach : bfsReachProb d B_max ν_crit T_2 (targetV c₀) (rem + 1) ps.bfs =
        ν_crit.real {0} * bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
            (bfsStep T_2 (targetV c₀) (0, 0) ps.bfs) +
          ∑ p ∈ P_jk, stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h'.1.1 p.1) *
            bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
              (bfsStep T_2 (targetV c₀) (p.2, torusStepToLattice hk3 h'.1.1 p.1) ps.bfs) := by
      rw [bfsReachProb_succ, ite_eq_right_iff.mpr (by simp [hdone_f]),
        stepAlphabet_def, Finset.sum_product]
      rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.zero_lt_succ B_max),
        Finset.sum_insert (by simp), zero_add, show B_max.succ = Order.succ B_max from rfl,
        Finset.Ico_succ_right_eq_Icc]
      congr 1
      · have h2 : ∑ y ∈ Finset.univ.image (ProbabilityTheory.lazyLatticeStep d),
            (ProbabilityTheory.lazyLatticeStepMeasure d).real {y} = 1 := by
          rw [Finset.sum_image (fun a _ b _ h ↦ ProbabilityTheory.lazyLatticeStep_injective d h)]
          simp only [ProbabilityTheory.lazyLatticeStepMeasure_real_step, Finset.sum_const,
            Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul]
          push_cast; have hpos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
          field_simp [hpos.ne']
        calc ∑ y ∈ Finset.univ.image (ProbabilityTheory.lazyLatticeStep d),
              stepOutcomeProb d ν_crit (0, y) *
                bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
                  (bfsStep T_2 (targetV c₀) (0, y) ps.bfs)
            = ∑ y ∈ Finset.univ.image (ProbabilityTheory.lazyLatticeStep d),
                (ν_crit.real {0} * (ProbabilityTheory.lazyLatticeStepMeasure d).real {y}) *
                  bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
                    (bfsStep T_2 (targetV c₀) (0, 0) ps.bfs) := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [stepOutcomeProb_def, bfsStep_zero_eq_of_bfsNonRoot T_2 (targetV c₀) hnon y]
          _ = ν_crit.real {0} * (∑ y ∈ Finset.univ.image (ProbabilityTheory.lazyLatticeStep d),
                (ProbabilityTheory.lazyLatticeStepMeasure d).real {y}) *
                bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
                  (bfsStep T_2 (targetV c₀) (0, 0) ps.bfs) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = ν_crit.real {0} * bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
                (bfsStep T_2 (targetV c₀) (0, 0) ps.bfs) := by rw [h2, mul_one]
      · conv_rhs => rw [Finset.sum_product, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k_val _ ↦ ?_
        refine Finset.sum_bij (fun y _ ↦ (torusBallStepEquiv hk3 h'.1.1
            ((Function.invFun (ProbabilityTheory.lazyLatticeStep d)) y)).1)
          (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_) (fun j hj ↦ ?_) (fun y hy ↦ ?_)
        · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
          rcases hy with ⟨s, rfl⟩
          rw [Function.leftInverse_invFun (ProbabilityTheory.lazyLatticeStep_injective d)]
          exact (torusBallStepEquiv hk3 h'.1.1 s).2
        · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy₁ hy₂
          rcases hy₁ with ⟨s₁, rfl⟩; rcases hy₂ with ⟨s₂, rfl⟩
          rw [Function.leftInverse_invFun (ProbabilityTheory.lazyLatticeStep_injective d),
            Function.leftInverse_invFun (ProbabilityTheory.lazyLatticeStep_injective d)] at heq
          have hinj := (torusBallStepEquiv hk3 h'.1.1).injective (Subtype.ext heq)
          rw [hinj]
        · simp only [Finset.mem_image, Finset.mem_univ, true_and]
          let s := (torusBallStepEquiv hk3 h'.1.1).symm ⟨j, hj⟩
          refine ⟨ProbabilityTheory.lazyLatticeStep d s, ⟨s, rfl⟩, ?_⟩
          rw [Function.leftInverse_invFun (ProbabilityTheory.lazyLatticeStep_injective d)]
          exact congrArg Subtype.val ((torusBallStepEquiv hk3 h'.1.1).apply_symm_apply ⟨j, hj⟩)
        · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
          rcases hy with ⟨s, rfl⟩
          rw [Function.leftInverse_invFun (ProbabilityTheory.lazyLatticeStep_injective d),
            torusBallStepEquiv_apply, torusStepToLattice_add_intToTorus]
    have hsum_prob : ν_crit.real {0} +
        ∑ p ∈ P_jk, stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h'.1.1 p.1) = 1 := by
      have h1 : ∑ k_val ∈ Finset.Icc 1 B_max, ν_crit.real {k_val} = 1 - ν_crit.real {0} := by
        have htot : ν_crit.real {0} + ∑ k_val ∈ Finset.Icc 1 B_max, ν_crit.real {k_val} = 1 := by
          rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
            (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _),
            ← measureReal_union (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
              simp only [Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_Icc] at hx1 hx2
              rcases hx2 with ⟨l, hl, rfl⟩; omega) .of_discrete (measure_ne_top _ _)
              (measure_ne_top _ _)]
          have hset_eq : ({0} : Set ℕ) ∪ (⋃ k_val ∈ Finset.Icc 1 B_max, ({k_val} : Set ℕ)) =
              (Set.Ioi B_max)ᶜ := by
            ext l; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
              Finset.mem_Icc, exists_prop, exists_eq_right', Set.mem_compl_iff, Set.mem_Ioi]
            omega
          rw [hset_eq, probReal_compl_eq_one_sub .of_discrete, Measure.real, hν_crit_B,
            ENNReal.toReal_zero, sub_zero]
        linarith only [htot]
      rw [Finset.sum_product]
      calc ν_crit.real {0} + ∑ j ∈ ProbabilityTheory.torusBall h'.1.1 1,
            ∑ k_val ∈ Finset.Icc 1 B_max,
              stepOutcomeProb d ν_crit (k_val, torusStepToLattice hk3 h'.1.1 j)
          = ν_crit.real {0} + ∑ j ∈ ProbabilityTheory.torusBall h'.1.1 1,
              (1 - ν_crit.real {0}) * (1 / (2 * (d : ℝ) + 1)) := by
            congr 1
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp_rw [stepOutcomeProb_def, lazyLatticeStepMeasure_real_torusStepToLattice hk3 hj,
              ← Finset.sum_mul, h1]
        _ = ν_crit.real {0} + (1 - ν_crit.real {0}) := by
            congr 1
            rw [Finset.sum_const, torusBall_one_card_eq hk3 h'.1.1, nsmul_eq_mul]
            push_cast; have hpos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
            field_simp [hpos.ne']
        _ = 1 := by ring
    calc (bfsReachProb d B_max ν_crit T_2 (targetV c₀) (rem + 1) ps.bfs -
          ((rem + 1 : ℕ) : ℝ) * err_step) * μ.real E
        = (ν_crit.real {0} * bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
              (bfsStep T_2 (targetV c₀) (0, 0) ps.bfs) -
            ν_crit.real {0} * ((rem : ℝ) * err_step) - err_step) * μ.real E +
            ∑ p ∈ P_jk, (stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h'.1.1 p.1) *
              bfsReachProb d B_max ν_crit T_2 (targetV c₀) rem
                (bfsStep T_2 (targetV c₀) (p.2, torusStepToLattice hk3 h'.1.1 p.1) ps.bfs) -
              stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h'.1.1 p.1) *
                ((rem : ℝ) * err_step)) * μ.real E := by
          rw [hsum_reach, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
          have hrem1 : ((rem + 1 : ℕ) : ℝ) * err_step =
              (ν_crit.real {0} + ∑ p ∈ P_jk,
                stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h'.1.1 p.1)) *
                ((rem : ℝ) * err_step) + err_step := by
            rw [hsum_prob, one_mul]; push_cast; ring
          rw [hrem1]; ring
      _ ≤ μ.real (B_0 ∩ GoodEnd) + ∑ p ∈ P_jk, μ.real (B_jk p ∩ GoodEnd) :=
          add_le_add h0_ge (Finset.sum_le_sum hp_ge)
      _ ≤ μ.real (E ∩ GoodEnd) := hmeas_sum

end BackwardProbeInduction

/-! ### 3. Full Single-Probe Fiber Bound and Reached Witness (`singleProbe_reached_fiber_ge`) -/

section SingleProbeBound

/-- **Single-probe reached fiber lower bound**: starting from
`h_root ∈ (pauseStubState st₀).Q_abandoned`, running `L_cap` steps of `greedyProbeChoice` under
`targetV` succeeds (`hit = false` and `bfs.reached = true`) on at least `(c_reach / 2) * μ.real E₀`
conditional measure. -/
theorem singleProbe_reached_fiber_ge {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} {θ μ_D δ_exp ε_A : ℝ} (hμD : 0 < μ_D)
    {B_max : ℕ} (hB2 : 2 ≤ B_max) {ν_sub : Measure ℕ} [IsProbabilityMeasure ν_sub]
    (hνB : ν_sub (Set.Ioi B_max) = 0) (hsup : 1 < offspringMean ν_sub)
    (hm_pos : (0 : ℝ) < (m : ℝ))
    (hm_peel : ∀ r < B_max, 0 < ν_sub.real (Set.Ioi r) →
      16 * (B_max : ℝ) / (μ_D * (m : ℝ)) ≤
        (1 - 1 / offspringMean ν_sub) * (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)))
    (hdeg_sub : ∀ c S, S ⊆ compartmentFinset d k m c → (#S : ℝ) ≤ δ_exp * (m : ℝ) →
      ∑ x ∈ S, (deg x : ℝ) ≤ ε_A * (m : ℝ))
    (htail_all : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (·.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) → h' ∉ A →
      ∀ (r : ℕ) (j : CompartmentIdx d k), j ∈ ProbabilityTheory.torusBall h'.1.1 1 →
        (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ≤
          (compartmentModelMeasure deg).real
            ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩
              {σ | σ h' ≠ h' ∧ (σ h').1 ∉ V_seen ∧ (σ h').1.1 = j ∧
                r < stepOffspring deg σ A V_seen B_max h'}))
    (hsub_all : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (·.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) → h' ∉ A →
      ∀ S : Finset (SimpleGraph.HalfEdge deg),
        (compartmentModelMeasure deg).real
            ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩ {σ | σ h' ∈ S}) ≤
          (8 * ((#S : ℝ) + 1) / (μ_D * (m : ℝ))) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (T_2 L_cap : ℕ) (hT2 : 1 ≤ T_2) (hL : 1 ≤ L_cap)
    (targetV : CompartmentIdx d k → Fin d → ℤ)
    (st₀ : StubState deg) (hinv₀ : StubInv st₀) (h_root : SimpleGraph.HalfEdge deg)
    (hmem₀ : h_root ∈ (pauseStubState st₀).Q_abandoned)
    (hV₀ : ∀ c, (#(st₀.V_seen.filter (·.1 = c)) : ℝ) + (L_cap : ℝ) ≤ δ_exp * (m : ℝ))
    {c_reach : ℝ} (_hc_nn : 0 ≤ c_reach)
    (hreach_lb : ∀ c₀ ∈ ProbabilityTheory.torusBall h_root.1.1 1,
      c_reach ≤ bfsReachProb d B_max (criticalThinnedLaw ν_sub) T_2 (targetV c₀) L_cap
        (BFSSeqState.init d))
    (herr_le : (L_cap : ℝ) *
        ((16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) + 8 * ((L_cap * B_max + 2 : ℕ) : ℝ)) /
          (μ_D * (m : ℝ))) ≤ c_reach / 2) :
    let μ := compartmentModelMeasure deg
    let ν_crit := criticalThinnedLaw ν_sub
    let E₀ := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st₀.A st₀.f σ}
    let choice := greedyProbeChoice hk3 θ B_max ν_crit
    let st_r0 := initSubtreeRoot st₀ h_root
    let ps₀ := SubtreeProbeState.init st_r0 h_root
    (c_reach / 2) * μ.real E₀ ≤
      μ.real (E₀ ∩ {σ |
        (runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps₀ L_cap).hit = false ∧
        (runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps₀ L_cap).bfs.reached = true}) := by
  intro μ ν_crit E₀ choice st_r0 ps₀
  classical
  obtain ⟨L', hL_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L_cap ≠ 0)
  have hL_sub : L_cap - 1 = L' := by omega
  let err_step : ℝ :=
    (16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) + 8 * ((L_cap * B_max + 2 : ℕ) : ℝ)) /
      (μ_D * (m : ℝ))
  have herr_nn : 0 ≤ err_step := by dsimp only [err_step]; positivity
  have hinv_r0 : StubInv st_r0 := hinv₀.initSubtreeRoot h_root
  have hQ_r0 : st_r0.Q_cur = [h_root] :=
    congrArg StubState.Q_cur (initSubtreeRoot_of_mem hmem₀)
  have hQn_r0 : st_r0.Q_next = [] := initSubtreeRoot_Q_next st₀ h_root
  have hgen_r0 : st_r0.gen = 0 := initSubtreeRoot_gen st₀ h_root
  have hroll_r0 : st_r0.rolloverGen = st_r0 := by
    rw [StubState.rolloverGen_def, ite_eq_right_iff.mpr fun h ↦ by
      have h1 := h.1; simp [hQ_r0] at h1]
  have hQ_ps0 : ps₀.st.rolloverGen.Q_cur = [h_root] := by
    dsimp only [ps₀]; rw [SubtreeProbeState.init_st, hroll_r0, hQ_r0]
  have hhit0 : ps₀.hit = false := SubtreeProbeState.init_hit st_r0 h_root
  have hbfs0 : ps₀.bfs = BFSSeqState.init d := SubtreeProbeState.init_bfs st_r0 h_root
  have hbfs_roll0 : ps₀.bfs.rolloverGen = BFSSeqState.init d := by
    rw [hbfs0, BFSSeqState.rolloverGen_def, ite_eq_right_iff.mpr fun h ↦ by
      have h1 := h.1; simp [BFSSeqState.init_def] at h1]
  have hbfs_done0 : ps₀.bfs.done T_2 = false := by
    simp [hbfs0, BFSSeqState.done_def, BFSSeqState.init_def]
  have hroot0 : ps₀.bfs.rolloverGen.isRoot = true := by
    rw [hbfs_roll0, BFSSeqState.isRoot_def, BFSSeqState.init_def]
  have hinv_ps0 : StubInv ps₀.st := by
    dsimp only [ps₀]; rw [SubtreeProbeState.init_st]; exact hinv_r0
  have hV_cur0 : ∀ c, (#(ps₀.st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ) := fun c ↦ by
    have h1 := hV₀ c
    have hnn : (0 : ℝ) ≤ (L_cap : ℝ) := Nat.cast_nonneg _
    dsimp only [ps₀]; rw [SubtreeProbeState.init_st, initSubtreeRoot_V_seen]
    linarith only [h1, hnn]
  have hA_cap0 : ∀ c, (#(ps₀.st.A.filter (·.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ) :=
    card_A_filter_le_of_V_seen_cap hdeg_sub hinv_ps0 hV_cur0
  have hh'_not_A : h_root ∉ ps₀.st.A := by
    simpa [StubState.rolloverGen_A] using
      hinv_ps0.rolloverGen.A_disj_Q_cur h_root (hQ_ps0 ▸ List.mem_cons_self)
  have htail_loc :=
    htail_all ps₀.st.A ps₀.st.f ps₀.st.V_seen h_root hinv_ps0.f_closed hA_cap0 hV_cur0 hh'_not_A
  have hsub_loc :=
    hsub_all ps₀.st.A ps₀.st.f ps₀.st.V_seen h_root hinv_ps0.f_closed hA_cap0 hV_cur0 hh'_not_A
  have hq_loc0 : ps₀.st.Q_cur.length + ps₀.st.Q_next.length ≤ 1 + L_cap * B_max := by
    dsimp only [ps₀]; rw [SubtreeProbeState.init_st, hQ_r0, hQn_r0]; simp
  obtain ⟨h_pos_out, _⟩ :=
    measureReal_greedy_outcomes hk3 hμD hB2 hνB hsup hm_pos hm_peel ps₀ hinv_ps0 hhit0 hQ_ps0
      htail_loc hsub_loc L_cap hq_loc0
  have hE₀_eq : E₀ = {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps₀.st.A ps₀.st.f σ} := by
    simp [E₀, ps₀, st_r0]
  let GoodEnd : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
    {σ | (runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps₀ L_cap).hit = false ∧
      (runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps₀ L_cap).bfs.reached = true}
  let F : Equiv.Perm (SimpleGraph.HalfEdge deg) → StubState deg :=
    fun σ ↦ (probeStepWith T_2 targetV choice σ ps₀).st
  have hallow_of_bal : ∀ σ, IsMacroBalancedMatching deg θ σ → IsAllowedPartialMatching σ :=
    fun σ hb ↦ (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1
  have hstep0 (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
      (hb : IsMacroBalancedMatching deg θ σ) (ha : AgreesOn st₀.A st₀.f σ) :
      let ps₁ := probeStepWith T_2 targetV choice σ ps₀
      StubInv ps₁.st ∧ AgreesOn ps₁.st.A ps₁.st.f σ ∧
      ps₀.st.A ⊆ ps₁.st.A ∧ AgreesOn ps₀.st.A ps₀.st.f ps₁.st.f ∧
      (∀ c, #(ps₁.st.V_seen.filter (·.1 = c)) ≤ #(ps₀.st.V_seen.filter (·.1 = c)) + 1) ∧
      ps₁.st.Q_cur.length + ps₁.st.Q_next.length ≤ 1 + B_max := by
    have hσ := (isAllowedPartialMatching_iff.mp (hallow_of_bal σ hb)).1
    have ha_r : AgreesOn ps₀.st.rolloverGen.A ps₀.st.rolloverGen.f σ := by
      simpa [StubState.rolloverGen_A, StubState.rolloverGen_f, ps₀, st_r0] using ha
    have hinv_r : StubInv ps₀.st.rolloverGen := hinv_ps0.rolloverGen
    have hbs_f : (ps₀.hit || ps₀.bfs.done T_2) = false := by simp [hhit0, hbfs_done0]
    have hst₁ : (probeStepWith T_2 targetV choice σ ps₀).st =
        popKeepStep (choice ps₀ σ).1 σ ps₀.st.rolloverGen := by
      rw [probeStepWith_def, subtreeProbeStep_def, ite_eq_right_iff.mpr (by simp [hbs_f])]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hst₁]; exact hinv_r.popKeepStep _ hσ ha_r
    · rw [hst₁]; exact agreesOn_popKeepStep_of_agreesOn _ hσ ha_r
    · rw [hst₁]; exact (A_subset_popKeepStep _ σ _).trans' (by simp)
    · rw [hst₁]
      simpa [StubState.rolloverGen_A, StubState.rolloverGen_f] using
        agreesOn_old_popKeepStep (choice ps₀ σ).1 hσ hinv_r ha_r
    · intro c; rw [hst₁]
      simpa [rolloverGen_V_seen] using
        card_filter_V_seen_popKeepStep_le (choice ps₀ σ).1 σ ps₀.st.rolloverGen c
    · have hqn : ps₀.st.rolloverGen.Q_next = [] := by
        dsimp only [ps₀]; rw [SubtreeProbeState.init_st, hroll_r0, hQn_r0]
      rw [hst₁, popKeepStep_def, hQ_ps0, hqn]; dsimp only
      split_ifs
      · simp only [List.length_nil, List.nil_append, List.length_take, zero_add]
        have hB : (choice ps₀ σ).1 ≤ B_max := greedyProbeChoice_le hk3 θ B_max ν_crit ps₀ σ
        omega
      · simp only [List.length_nil, List.erase_nil, zero_add]; omega
  have hchoice_congr : ps₀.hit = false → ps₀.bfs.done T_2 = false →
      match ps₀.st.rolloverGen.Q_cur with
      | [] => ∀ σ σ', choice ps₀ σ' = choice ps₀ σ
      | h'' :: _ => ∀ σ σ', σ' h'' = σ h'' → choice ps₀ σ' = choice ps₀ σ := by
    intro _ _; rw [hQ_ps0]
    intro σ σ' heq
    have hc := greedyProbeChoice_congr hk3 θ B_max ν_crit ps₀ σ σ'
    rw [hQ_ps0] at hc; exact hc heq
  have hF_det : ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn st₀.A st₀.f σ →
      ∀ σ', IsMacroBalancedMatching deg θ σ' → AgreesOn (F σ).A (F σ).f σ' → F σ' = F σ := by
    intro σ hb ha σ' _ ha'
    have heq_on : ∀ x ∈ (probeStepWith T_2 targetV choice σ ps₀).st.A, σ' x = σ x :=
      fun x hx ↦ (agreesOn_iff.mp ha' x hx).trans
        (agreesOn_iff.mp (hstep0 σ hb ha).2.1 x hx).symm
    exact congrArg SubtreeProbeState.st (probeStepWith_congr_of_eqOn T_2 targetV choice
      (fun h1 h2 ↦ by
        have hc := hchoice_congr h1 h2; rw [hQ_ps0] at hc ⊢; exact fun heq ↦ hc σ σ' heq)
      heq_on)
  obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition F
    (fun σ hb ha ↦ by simpa [ps₀, st_r0] using (hstep0 σ hb ha).2.2.1)
    (fun σ hb ha ↦ by simpa [ps₀, st_r0] using (hstep0 σ hb ha).2.2.2.1)
    (fun σ hb ha ↦ (hstep0 σ hb ha).2.1) hF_det
  let E' (st₁ : StubState deg) : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
    {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st₁.A st₁.f σ}
  have hfiber_const : ∀ st₁ ∈ I, ∀ σ₀ σ,
      IsMacroBalancedMatching deg θ σ₀ → AgreesOn st₀.A st₀.f σ₀ → F σ₀ = st₁ →
      IsMacroBalancedMatching deg θ σ → AgreesOn st₁.A st₁.f σ →
      σ h_root = σ₀ h_root ∧ choice ps₀ σ = choice ps₀ σ₀ ∧
        hitStep σ ps₀.st = hitStep σ₀ ps₀.st ∧
        probeStepWith T_2 targetV choice σ ps₀ = probeStepWith T_2 targetV choice σ₀ ps₀ := by
    intro st₁ _ σ₀ σ hb₀ ha₀ hF0 _ ha
    have hA_h' : h_root ∈ st₁.A := by
      rw [← hF0]; dsimp only [F]
      have hbs_f : (ps₀.hit || ps₀.bfs.done T_2) = false := by simp [hhit0, hbfs_done0]
      rw [probeStepWith_def, subtreeProbeStep_def, ite_eq_right_iff.mpr (by simp [hbs_f])]
      dsimp only; rw [popKeepStep_def, hQ_ps0]; dsimp only
      split_ifs <;> exact Finset.mem_insert_self _ _
    have hσ_h' : σ h_root = σ₀ h_root :=
      (agreesOn_iff.mp ha h_root hA_h').trans
        (agreesOn_iff.mp (hF0 ▸ (hstep0 σ₀ hb₀ ha₀).2.1) h_root hA_h').symm
    have hch_eq : choice ps₀ σ = choice ps₀ σ₀ := by
      have hc := greedyProbeChoice_congr hk3 θ B_max ν_crit ps₀ σ₀ σ
      rw [hQ_ps0] at hc; exact hc hσ_h'
    have hhit_eq : hitStep σ ps₀.st = hitStep σ₀ ps₀.st := by
      simp only [hitStep_def, hQ_ps0, hσ_h']
    have hps_eq : probeStepWith T_2 targetV choice σ ps₀ =
        probeStepWith T_2 targetV choice σ₀ ps₀ := by
      refine probeStepWith_congr_of_eqOn T_2 targetV choice
        (fun h1 h2 ↦ by
          have hc := hchoice_congr h1 h2; rw [hQ_ps0] at hc ⊢; exact fun heq ↦ hc σ₀ σ heq)
        fun x hx ↦ ?_
      have hx' : x ∈ st₁.A := hF0 ▸ hx
      exact (agreesOn_iff.mp ha x hx').trans
        (agreesOn_iff.mp (hF0 ▸ (hstep0 σ₀ hb₀ ha₀).2.1) x hx').symm
    exact ⟨hσ_h', hch_eq, hhit_eq, hps_eq⟩
  let P_jk := ProbabilityTheory.torusBall h_root.1.1 1 ×ˢ Finset.Icc 1 B_max
  let B_jk (p : CompartmentIdx d k × ℕ) : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
    E₀ ∩ {σ | choice ps₀ σ = (p.2, torusStepToLattice hk3 h_root.1.1 p.1) ∧
      hitStep σ ps₀.st = false}
  have hdisj_jk : (↑P_jk : Set (CompartmentIdx d k × ℕ)).PairwiseDisjoint
      (fun p ↦ B_jk p ∩ GoodEnd) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    refine Set.disjoint_left.mpr fun σ ⟨⟨_, h1, _⟩, _⟩ ⟨⟨_, h2, _⟩, _⟩ ↦ hne ?_
    have heq := h1.symm.trans h2
    exact Prod.ext (injOn_torusStepToLattice hk3 h_root.1.1 hp₁.1 hp₂.1 (Prod.ext_iff.mp heq).2)
      (Prod.ext_iff.mp heq).1
  have hbucket_ge (p : CompartmentIdx d k × ℕ) (hp : p ∈ P_jk) :
      max 0 (bfsReachProb d B_max ν_crit T_2 (targetV p.1) L'
          (bfsStep T_2 0 (p.2, 0) (BFSSeqState.init d)) - (L' : ℝ) * err_step) *
        μ.real (B_jk p) ≤
      μ.real (B_jk p ∩ GoodEnd) := by
    have hp' := Finset.mem_product.mp hp
    let I_b := I.filter fun st₁ ↦ ∃ σ ∈ E' st₁,
      choice ps₀ σ = (p.2, torusStepToLattice hk3 h_root.1.1 p.1) ∧ hitStep σ ps₀.st = false
    have hIb_eq : ∀ st₁ ∈ I_b, E' st₁ ⊆ B_jk p := fun st₁ hst₁ σ hσE' ↦ by
      have hst₁_I := (Finset.mem_filter.mp hst₁).1
      obtain ⟨σw, hσw, hchw, hhitw⟩ := (Finset.mem_filter.mp hst₁).2
      obtain ⟨⟨σ₀, hb₀, ha₀, hF0⟩, hAsub, hAold, -, -⟩ := hI st₁ hst₁_I
      have hc1 := hfiber_const st₁ hst₁_I σ₀ σw hb₀ ha₀ hF0 hσw.1 hσw.2
      have hc2 := hfiber_const st₁ hst₁_I σ₀ σ hb₀ ha₀ hF0 hσE'.1 hσE'.2
      have hσE : σ ∈ E₀ := ⟨hσE'.1, agreesOn_iff.mpr fun x hx ↦
        (agreesOn_iff.mp hσE'.2 x (hAsub hx)).trans (agreesOn_iff.mp hAold x hx)⟩
      exact ⟨hσE, hc2.2.1.trans (hc1.2.1.symm.trans hchw),
        hc2.2.2.1.trans (hc1.2.2.1.symm.trans hhitw)⟩
    have hB_union : B_jk p = ⋃ st₁ ∈ I_b, E' st₁ := by
      ext σ; simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hσB
        have hσE : σ ∈ {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st₀.A st₀.f σ} := hσB.1
        rcases Set.mem_iUnion₂.mp (hunion ▸ hσE) with ⟨st₁, hst₁, hσE'⟩
        exact ⟨st₁, Finset.mem_filter.mpr ⟨hst₁, σ, hσE', hσB.2⟩, hσE'⟩
      · rintro ⟨st₁, hst₁, hσE'⟩; exact hIb_eq st₁ hst₁ hσE'
    have hB_meas : μ.real (B_jk p) = ∑ st₁ ∈ I_b, μ.real (E' st₁) := by
      rw [hB_union]
      exact measureReal_biUnion_finset
        (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
        (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
    have hB_good : μ.real (B_jk p ∩ GoodEnd) = ∑ st₁ ∈ I_b, μ.real (E' st₁ ∩ GoodEnd) := by
      rw [hB_union, Set.iUnion₂_inter]
      exact measureReal_biUnion_finset
        (fun s₁ hs₁ s₂ hs₂ hne ↦ ((hdisj.subset (Finset.coe_subset.mpr
          (Finset.filter_subset _ _))) hs₁ hs₂ hne).mono
          Set.inter_subset_left Set.inter_subset_left)
        (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
    rw [hB_meas, hB_good, Finset.mul_sum]
    refine Finset.sum_le_sum fun st₁ hst₁ ↦ ?_
    have hst₁_I := (Finset.mem_filter.mp hst₁).1
    obtain ⟨σw, hσw, hchw, hhitw⟩ := (Finset.mem_filter.mp hst₁).2
    obtain ⟨⟨σ₀, hb₀, ha₀, hF0⟩, -, -, -, -⟩ := hI st₁ hst₁_I
    have hpres₀ := hstep0 σ₀ hb₀ ha₀
    have hcw := hfiber_const st₁ hst₁_I σ₀ σw hb₀ ha₀ hF0 hσw.1 hσw.2
    let ps₁ := probeStepWith T_2 targetV choice σ₀ ps₀
    have hch₀ : choice ps₀ σ₀ = (p.2, torusStepToLattice hk3 h_root.1.1 p.1) :=
      hcw.2.1.symm.trans hchw
    have hps₁_st : ps₁.st = st₁ := hF0
    have hps₁_eq : ps₁ = ⟨popKeepStep (choice ps₀ σ₀).1 σ₀ ps₀.st.rolloverGen,
        hitStep σ₀ ps₀.st, bfsPopStep T_2 (targetV (nextAnchorComp (choice ps₀ σ₀).2 ps₀))
          (choice ps₀ σ₀) ps₀.bfs.rolloverGen,
        nextAnchorComp (choice ps₀ σ₀).2 ps₀,
        targetV (nextAnchorComp (choice ps₀ σ₀).2 ps₀)⟩ := by
      dsimp only [ps₁]
      rw [probeStepWith_def, subtreeProbeStep_def]
      simp [hhit0, hbfs_done0, hroot0]
    have hps₁_hit : ps₁.hit = false := by rw [hps₁_eq]; exact hcw.2.2.1.symm.trans hhitw
    have hc₀_1 : ps₁.c₀ = p.1 := by
      rw [hps₁_eq]; dsimp only
      rw [nextAnchorComp_of_root _ hroot0 hQ_ps0, hch₀]
      exact add_intToTorus_torusStepToLattice hk3 hp'.1
    have hv_1 : ps₁.vTarget = targetV p.1 := by
      rw [hps₁_eq]; dsimp only
      rw [nextAnchorComp_of_root _ hroot0 hQ_ps0, hch₀,
        add_intToTorus_torusStepToLattice hk3 hp'.1]
    have hbfs_1 : ps₁.bfs = bfsStep T_2 0 (p.2, 0) (BFSSeqState.init d) := by
      rw [hps₁_eq]; dsimp only
      have hb : bfsPopStep T_2 (targetV (nextAnchorComp (choice ps₀ σ₀).2 ps₀))
          (choice ps₀ σ₀) ps₀.bfs.rolloverGen =
          bfsStep T_2 (targetV (nextAnchorComp (choice ps₀ σ₀).2 ps₀))
            (choice ps₀ σ₀) ps₀.bfs := by
        rw [bfsStep_def, ite_eq_right_iff.mpr (by simp [hbfs_done0])]
      rw [hb, hch₀, hbfs0]
      exact bfsStep_init_eq_of_ge_one hT2 _ 0 p.2 _ 0
    have hch₀' : greedyProbeChoice hk3 θ B_max ν_crit ps₀ σ₀ =
        (p.2, torusStepToLattice hk3 h_root.1.1 p.1) := hch₀
    have hcur_1 : ps₁.st.Q_cur.length = ps₁.bfs.q_cur.length := by
      have hk1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp'.2).1
      have hcoup := greedyProbeChoice_hcoup hk3 θ B_max ν_crit ps₀ σ₀
      rw [hQ_ps0] at hcoup
      obtain ⟨hne, hnotV, _, _⟩ := hcoup (by rw [hch₀']; exact hk1)
      have hfresh : σ₀ h_root ≠ h_root ∧ (σ₀ h_root).1 ∉ ps₀.st.rolloverGen.V_seen :=
        ⟨hne, hnotV⟩
      rw [hps₁_eq]; dsimp only
      rw [popKeepStep_def, hQ_ps0]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hfresh h,
        bfsPopStep_def, hbfs_roll0, BFSSeqState.init_def]; simp
    have hnext_1 : ps₁.st.Q_next.length = ps₁.bfs.q_next.length := by
      have hk1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp'.2).1
      have hcoup := greedyProbeChoice_hcoup hk3 θ B_max ν_crit ps₀ σ₀
      rw [hQ_ps0] at hcoup
      obtain ⟨hne, hnotV, hstep_le, _⟩ := hcoup (by rw [hch₀']; exact hk1)
      have hfresh : σ₀ h_root ≠ h_root ∧ (σ₀ h_root).1 ∉ ps₀.st.rolloverGen.V_seen :=
        ⟨hne, hnotV⟩
      have hdeg_le : p.2 ≤ deg (σ₀ h_root).1 - 1 := by
        have := hstep_le
        rw [hch₀'] at this
        rw [stepOffspring_def, ite_eq_left_iff.mpr fun h ↦ absurd hfresh h] at this
        exact this.trans (min_le_left _ _)
      have htake_len : ((vertexHalfEdgesOther deg (σ₀ h_root)).take p.2).length = p.2 := by
        rw [List.length_take, length_vertexHalfEdgesOther]; exact min_eq_left hdeg_le
      have hqn0 : ps₀.st.rolloverGen.Q_next = [] := by
        dsimp only [ps₀]; rw [SubtreeProbeState.init_st, hroll_r0, hQn_r0]
      rw [hps₁_eq]; dsimp only
      rw [popKeepStep_def, hQ_ps0]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hfresh h,
        bfsPopStep_def, hbfs_roll0, BFSSeqState.init_def]; dsimp only
      rw [hch₀, hqn0]; simp [htake_len]
    have hgen_1 : ps₁.st.gen = ps₁.bfs.gen := by
      rw [hps₁_eq]; dsimp only
      rw [popKeepStep_gen, bfsPopStep_gen, hbfs_roll0, BFSSeqState.init_def]
      dsimp only [ps₀]; rw [SubtreeProbeState.init_st, hroll_r0, hgen_r0]
    have hnon_1 : bfsNonRoot ps₁.bfs := by rw [hbfs_1]; exact bfsNonRoot_step_init T_2 0 (p.2, 0)
    have hV_bd1 : ∀ c, (#(ps₁.st.V_seen.filter (·.1 = c)) : ℝ) + (L' : ℝ) ≤ δ_exp * (m : ℝ) :=
      fun c ↦ by
        have h1 : (#(ps₁.st.V_seen.filter (·.1 = c)) : ℝ) ≤
            (#(ps₀.st.V_seen.filter (·.1 = c)) : ℝ) + 1 := by
          exact_mod_cast hpres₀.2.2.2.2.1 c
        have h2 := hV₀ c
        have hV0_eq : ps₀.st.V_seen = st₀.V_seen := by
          dsimp only [ps₀]; rw [SubtreeProbeState.init_st, initSubtreeRoot_V_seen]
        rw [← hV0_eq, hL_eq, Nat.succ_eq_add_one] at h2
        push_cast at h2
        linarith only [h1, h2]
    have hq_bd1 : ps₁.st.Q_cur.length + ps₁.st.Q_next.length + L' * B_max ≤ 1 + L_cap * B_max := by
      have h1 : ps₁.st.Q_cur.length + ps₁.st.Q_next.length ≤ 1 + B_max := hpres₀.2.2.2.2.2
      rw [hL_eq, Nat.succ_eq_add_one, Nat.add_mul, one_mul]; omega
    have h_ih := bfsProbe_fiber_ge_of_pos hk3 hμD hB2 hνB hsup hm_pos hm_peel hdeg_sub htail_all
      hsub_all T_2 L_cap targetV p.1 L' ps₁ (hps₁_st ▸ hpres₀.1) hps₁_hit hcur_1 hnext_1 hgen_1
      hnon_1 hc₀_1 hv_1 hV_bd1 hq_bd1
    dsimp only at h_ih
    rw [hbfs_1, hps₁_st] at h_ih
    have hsub_good : E' st₁ ∩ {σ |
          (runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps₁ L').hit = false ∧
          (runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps₁ L').bfs.reached = true} ⊆
        E' st₁ ∩ GoodEnd := by
      intro σ ⟨hσE', hpf⟩
      refine ⟨hσE', ?_⟩
      dsimp only [GoodEnd, Set.mem_ofPred_eq]
      rw [hL_eq, runSubtreeProbe_const_succ']
      have hcσ := hfiber_const st₁ hst₁_I σ₀ σ hb₀ ha₀ hF0 hσE'.1 hσE'.2
      rwa [hcσ.2.2.2]
    by_cases hneg : bfsReachProb d B_max ν_crit T_2 (targetV p.1) L'
        (bfsStep T_2 0 (p.2, 0) (BFSSeqState.init d)) - (L' : ℝ) * err_step ≤ 0
    · rw [max_eq_left hneg, zero_mul]; exact measureReal_nonneg
    · rw [max_eq_right (le_of_not_ge hneg)]
      exact h_ih.trans (measureReal_mono hsub_good (measure_ne_top _ _))
  have hsum_step : ∑ p ∈ P_jk,
      (bfsReachProb d B_max ν_crit T_2 (targetV p.1) L'
          (bfsStep T_2 0 (p.2, 0) (BFSSeqState.init d)) - (L' : ℝ) * err_step) *
        stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h_root.1.1 p.1) * μ.real E₀ ≤
      μ.real (E₀ ∩ GoodEnd) := by
    calc ∑ p ∈ P_jk,
          (bfsReachProb d B_max ν_crit T_2 (targetV p.1) L'
              (bfsStep T_2 0 (p.2, 0) (BFSSeqState.init d)) - (L' : ℝ) * err_step) *
            stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h_root.1.1 p.1) * μ.real E₀
        ≤ ∑ p ∈ P_jk,
            max 0 (bfsReachProb d B_max ν_crit T_2 (targetV p.1) L'
              (bfsStep T_2 0 (p.2, 0) (BFSSeqState.init d)) - (L' : ℝ) * err_step) *
            (stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h_root.1.1 p.1) *
              μ.real E₀) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by
            rw [stepOutcomeProb_def]; exact mul_nonneg measureReal_nonneg measureReal_nonneg)
            measureReal_nonneg)
      _ ≤ ∑ p ∈ P_jk,
            max 0 (bfsReachProb d B_max ν_crit T_2 (targetV p.1) L'
              (bfsStep T_2 0 (p.2, 0) (BFSSeqState.init d)) - (L' : ℝ) * err_step) *
            μ.real (B_jk p) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp' := Finset.mem_product.mp hp
          refine mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)
          have hp_out := h_pos_out p.1 hp'.1 p.2 hp'.2
          change stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h_root.1.1 p.1) *
              μ.real {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps₀.st.A ps₀.st.f σ} ≤
            μ.real ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps₀.st.A ps₀.st.f σ} ∩
              {σ | choice ps₀ σ = (p.2, torusStepToLattice hk3 h_root.1.1 p.1) ∧
                hitStep σ ps₀.st = false}) at hp_out
          rwa [← hE₀_eq] at hp_out
      _ ≤ ∑ p ∈ P_jk, μ.real (B_jk p ∩ GoodEnd) := Finset.sum_le_sum hbucket_ge
      _ = μ.real (⋃ p ∈ P_jk, (B_jk p ∩ GoodEnd)) :=
          (measureReal_biUnion_finset hdisj_jk (fun _ _ ↦ .of_discrete)
            (fun _ _ ↦ measure_ne_top _ _)).symm
      _ ≤ μ.real (E₀ ∩ GoodEnd) :=
          measureReal_mono (Set.iUnion₂_subset fun p _ σ ⟨⟨hσE, _⟩, hG⟩ ↦ ⟨hσE, hG⟩)
            (measure_ne_top _ _)
  have hsum_val : (c_reach - (L' : ℝ) * err_step) ≤ ∑ p ∈ P_jk,
      (bfsReachProb d B_max ν_crit T_2 (targetV p.1) L'
          (bfsStep T_2 0 (p.2, 0) (BFSSeqState.init d)) - (L' : ℝ) * err_step) *
        stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h_root.1.1 p.1) := by
    rw [Finset.sum_product]
    have h_inner (j : CompartmentIdx d k) (hj : j ∈ ProbabilityTheory.torusBall h_root.1.1 1) :
        (c_reach - (L' : ℝ) * err_step) * (1 / (2 * (d : ℝ) + 1)) ≤
          ∑ k₀ ∈ Finset.Icc 1 B_max,
            (bfsReachProb d B_max ν_crit T_2 (targetV j) L'
                (bfsStep T_2 0 (k₀, 0) (BFSSeqState.init d)) - (L' : ℝ) * err_step) *
              stepOutcomeProb d ν_crit (k₀, torusStepToLattice hk3 h_root.1.1 j) := by
      have h1 : c_reach ≤ ∑ k₀ ∈ Finset.Icc 1 B_max, ν_crit.real {k₀} *
          bfsReachProb d B_max ν_crit T_2 (targetV j) L'
            (bfsStep T_2 0 (k₀, 0) (BFSSeqState.init d)) := by
        have hrb := hreach_lb j hj
        rwa [bfsReachProb_init_eq_sum ν_crit hT2 hL (targetV j), hL_sub] at hrb
      have h2 : ∑ k₀ ∈ Finset.Icc 1 B_max, ν_crit.real {k₀} ≤ 1 := by
        have _ : IsProbabilityMeasure ν_crit :=
          isProbabilityMeasure_criticalThinnedLaw ν_sub hsup.le
        rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
          (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)]
        exact measureReal_le_one
      have h3 : c_reach - (L' : ℝ) * err_step ≤ ∑ k₀ ∈ Finset.Icc 1 B_max,
          (bfsReachProb d B_max ν_crit T_2 (targetV j) L'
              (bfsStep T_2 0 (k₀, 0) (BFSSeqState.init d)) - (L' : ℝ) * err_step) *
            ν_crit.real {k₀} := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_comm _ (ν_crit.real _)]
        have hmul_le : (L' : ℝ) * err_step * ∑ k₀ ∈ Finset.Icc 1 B_max, ν_crit.real {k₀} ≤
            (L' : ℝ) * err_step :=
          mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) herr_nn) h2
        linarith only [h1, hmul_le]
      calc (c_reach - (L' : ℝ) * err_step) * (1 / (2 * (d : ℝ) + 1))
          ≤ (∑ k₀ ∈ Finset.Icc 1 B_max,
              (bfsReachProb d B_max ν_crit T_2 (targetV j) L'
                  (bfsStep T_2 0 (k₀, 0) (BFSSeqState.init d)) - (L' : ℝ) * err_step) *
                ν_crit.real {k₀}) * (1 / (2 * (d : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = ∑ k₀ ∈ Finset.Icc 1 B_max,
              (bfsReachProb d B_max ν_crit T_2 (targetV j) L'
                  (bfsStep T_2 0 (k₀, 0) (BFSSeqState.init d)) - (L' : ℝ) * err_step) *
                stepOutcomeProb d ν_crit (k₀, torusStepToLattice hk3 h_root.1.1 j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
            rw [stepOutcomeProb_def, lazyLatticeStepMeasure_real_torusStepToLattice hk3 hj,
              mul_assoc]
    have hsum_j := Finset.sum_le_sum h_inner
    rw [Finset.sum_const, torusBall_one_card_eq hk3 h_root.1.1, nsmul_eq_mul] at hsum_j
    have hinv_eq : ((2 * d + 1 : ℕ) : ℝ) * ((c_reach - (L' : ℝ) * err_step) *
        (1 / (2 * (d : ℝ) + 1))) = c_reach - (L' : ℝ) * err_step := by
      push_cast; have hpos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
    rwa [hinv_eq] at hsum_j
  have hc_half : c_reach / 2 ≤ c_reach - (L' : ℝ) * err_step := by
    have hL' : (L' : ℝ) ≤ (L_cap : ℝ) := by rw [hL_eq]; exact_mod_cast Nat.le_succ L'
    have h1 : (L' : ℝ) * err_step ≤ (L_cap : ℝ) * err_step :=
      mul_le_mul_of_nonneg_right hL' herr_nn
    dsimp only [err_step] at h1
    linarith only [h1, herr_le]
  calc (c_reach / 2) * μ.real E₀
      ≤ (c_reach - (L' : ℝ) * err_step) * μ.real E₀ :=
        mul_le_mul_of_nonneg_right hc_half measureReal_nonneg
    _ ≤ (∑ p ∈ P_jk,
          (bfsReachProb d B_max ν_crit T_2 (targetV p.1) L'
              (bfsStep T_2 0 (p.2, 0) (BFSSeqState.init d)) - (L' : ℝ) * err_step) *
            stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h_root.1.1 p.1)) * μ.real E₀ :=
        mul_le_mul_of_nonneg_right hsum_val measureReal_nonneg
    _ = ∑ p ∈ P_jk,
          (bfsReachProb d B_max ν_crit T_2 (targetV p.1) L'
              (bfsStep T_2 0 (p.2, 0) (BFSSeqState.init d)) - (L' : ℝ) * err_step) *
            stepOutcomeProb d ν_crit (p.2, torusStepToLattice hk3 h_root.1.1 p.1) * μ.real E₀ := by
        rw [Finset.sum_mul]
    _ ≤ μ.real (E₀ ∩ GoodEnd) := hsum_step

/-- Deterministic witness extraction from a successful lockstep probe run: if `ps_end.hit = false`
and `ps_end.bfs.reached = true`, then `ps_end.st.Q_next` contains a half-edge `h_w` whose vertex
is fresh (`∈ ps_end.st.V_seen \ st₀.V_seen`), has `deg h_w.1 ≥ 1`, lies in
`componentFinset σ h_root.1`, and lies in compartment
`ps_end.c₀ + intToTorus (targetV ps_end.c₀)` with `ps_end.c₀ ∈ torusBall h_root.1.1 1`. -/
theorem reached_witness_of_runSubtreeProbe {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} {θ : ℝ} {B_max : ℕ} (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (hL : 1 ≤ L_cap) (targetV : CompartmentIdx d k → Fin d → ℤ)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hbal : IsMacroBalancedMatching deg θ σ)
    {st₀ : StubState deg} (hinv₀ : StubInv st₀) (hagr₀ : AgreesOn st₀.A st₀.f σ)
    {h_root : SimpleGraph.HalfEdge deg} (hmem₀ : h_root ∈ (pauseStubState st₀).Q_abandoned)
    (hnot : (runSubtreeProbe T_2 targetV (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit) σ
      (SubtreeProbeState.init (initSubtreeRoot st₀ h_root) h_root) L_cap).hit = false)
    (hreach : (runSubtreeProbe T_2 targetV (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit) σ
      (SubtreeProbeState.init (initSubtreeRoot st₀ h_root) h_root) L_cap).bfs.reached = true) :
    let ps_end := runSubtreeProbe T_2 targetV
      (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit) σ
      (SubtreeProbeState.init (initSubtreeRoot st₀ h_root) h_root) L_cap
    ∃ h_w ∈ ps_end.st.Q_next,
      h_w.1 ∈ ps_end.st.V_seen \ st₀.V_seen ∧
      h_w.1 ∈ componentFinset σ h_root.1 ∧
      1 ≤ deg h_w.1 ∧
      ps_end.c₀ ∈ ProbabilityTheory.torusBall h_root.1.1 1 ∧
      h_w.1.1 = ps_end.c₀ + ProbabilityTheory.intToTorus (L := k) (targetV ps_end.c₀) := by
  intro ps_end
  have hallow : IsAllowedPartialMatching σ :=
    (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1
  have hspec := runSubtreeProbe_spec T_2 B_max targetV
    (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit)
    (fun _ ps τ ↦ greedyProbeChoice_le hk3 θ B_max ν_crit ps τ)
    hallow hinv₀ hagr₀ hmem₀
    (fun _ ps _ _ ↦ greedyProbeChoice_hcoup hk3 θ B_max ν_crit ps σ) L_cap
  have hlock := hspec.2.2.2.2.2.2.2.2.2 hnot
  obtain ⟨h_w, hw_mem, hw_comp⟩ := hlock.reached_witness hreach
  have hinv_end : StubInv ps_end.st := hspec.1
  have hcinv_end : StubCompInv σ h_root.1 ps_end.st := hspec.2.1
  have hw_Vcur : h_w.1 ∈ ps_end.st.V_cur := hinv_end.Q_next_in_V_cur h_w hw_mem
  have hw_Vseen : h_w.1 ∈ ps_end.st.V_seen := hinv_end.V_cur_sub hw_Vcur
  have hw_not_old : h_w.1 ∉ st₀.V_seen := by
    have h1 := hlock.next_notMem_V_seen h_w hw_mem
    rwa [initSubtreeRoot_V_seen] at h1
  have hw_comp_v : h_w.1 ∈ componentFinset σ h_root.1 := hcinv_end.V_cur_sub_comp hw_Vcur
  have hdeg_w : 1 ≤ deg h_w.1 := Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨h_w.2⟩).ne'
  have hQ_init : (initSubtreeRoot st₀ h_root).Q_cur = [h_root] :=
    congrArg StubState.Q_cur (initSubtreeRoot_of_mem hmem₀)
  have hbfs_tr := runSubtreeProbe_bfs_eq_runBFSTrace_of_not_hit T_2 targetV
    (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit) σ hQ_init L_cap hnot
  obtain ⟨hc₀_eq, hv_eq, _, _⟩ := hbfs_tr.2 hL
  dsimp only at hc₀_eq hv_eq
  rw [runSubtreeProbe_zero] at hc₀_eq hv_eq
  change ps_end.c₀ = _ at hc₀_eq
  change ps_end.vTarget = _ at hv_eq
  have hbfs_eq0 := hbfs_tr.1
  dsimp only at hbfs_eq0
  rw [runSubtreeProbe_zero] at hbfs_eq0
  have hk1 : 1 ≤ (greedyProbeChoice hk3 θ B_max ν_crit
      (SubtreeProbeState.init (initSubtreeRoot st₀ h_root) h_root) σ).1 := by
    by_contra hlt
    have h0 : (greedyProbeChoice hk3 θ B_max ν_crit
        (SubtreeProbeState.init (initSubtreeRoot st₀ h_root) h_root) σ).1 = 0 := by omega
    have h1 : (runBFSTrace T_2 (targetV (h_root.1.1 + ProbabilityTheory.intToTorus (L := k)
        (greedyProbeChoice hk3 θ B_max ν_crit
          (SubtreeProbeState.init (initSubtreeRoot st₀ h_root) h_root) σ).2))
        (fun t ↦ greedyProbeChoice hk3 θ B_max ν_crit
          (runSubtreeProbe T_2 targetV (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit) σ
            (SubtreeProbeState.init (initSubtreeRoot st₀ h_root) h_root) t) σ) L_cap).reached =
        true := by
      rw [← hbfs_eq0]
      exact hreach
    obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L_cap ≠ 0)
    have hstep0 : ∀ t, (runBFSTrace T_2
        (targetV (h_root.1.1 + ProbabilityTheory.intToTorus (L := k)
          (greedyProbeChoice hk3 θ B_max ν_crit
            (SubtreeProbeState.init (initSubtreeRoot st₀ h_root) h_root) σ).2))
        (fun t ↦ greedyProbeChoice hk3 θ B_max ν_crit
          (runSubtreeProbe T_2 targetV (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit) σ
            (SubtreeProbeState.init (initSubtreeRoot st₀ h_root) h_root) t) σ) (t + 1)) =
        ⟨[], [], 0, false⟩ := fun t ↦ by
      induction t with
      | zero =>
        rw [runBFSTrace_succ, runBFSTrace_zero, runSubtreeProbe_zero, bfsStep_def,
          ite_eq_right_iff.mpr (by simp [BFSSeqState.done_def, BFSSeqState.init_def])]
        have hroll : (BFSSeqState.init d).rolloverGen = BFSSeqState.init d := by
          rw [BFSSeqState.rolloverGen_def, ite_eq_right_iff.mpr fun h ↦ by
            have h2 := h.1; simp [BFSSeqState.init_def] at h2]
        rw [hroll, bfsPopStep_def, BFSSeqState.init_def]; simp [h0]
      | succ t ih =>
        rw [runBFSTrace_succ, ih, bfsStep_of_done _ _ _ (by simp [BFSSeqState.done_def])]
    rw [hstep0 L'] at h1
    simp at h1
  have hQ_r0 : (SubtreeProbeState.init (initSubtreeRoot st₀ h_root) h_root).st.rolloverGen.Q_cur =
      [h_root] := by
    rw [SubtreeProbeState.init_st, StubState.rolloverGen_def,
      ite_eq_right_iff.mpr fun h ↦ by have h2 := h.1; simp [hQ_init] at h2, hQ_init]
  have hc₀_ball : ps_end.c₀ ∈ ProbabilityTheory.torusBall h_root.1.1 1 := by
    have hcoup := greedyProbeChoice_hcoup hk3 θ B_max ν_crit
      (SubtreeProbeState.init (initSubtreeRoot st₀ h_root) h_root) σ
    rw [hQ_r0] at hcoup
    obtain ⟨hne, _, _, hcomp⟩ := hcoup hk1
    have hcomp_c₀ : ps_end.c₀ = (σ h_root).1.1 := by rw [hc₀_eq, hcomp]
    rw [hcomp_c₀]
    exact mem_torusBall_one_iff_areAllowedCompartments.mpr
      ((isAllowedPartialMatching_iff.mp hallow).2 h_root hne)
  exact ⟨h_w, hw_mem, Finset.mem_sdiff.mpr ⟨hw_Vseen, hw_not_old⟩, hw_comp_v, hdeg_w,
    hc₀_ball, by
      change h_w.1.1 = ps_end.c₀ + ProbabilityTheory.intToTorus (L := k) ps_end.vTarget at hw_comp
      rw [hw_comp, hv_eq, ← hc₀_eq]⟩

end SingleProbeBound

end Papers.arxiv_2108_04112
